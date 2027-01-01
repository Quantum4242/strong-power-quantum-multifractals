import FractalTimeEmpiricalSampling
import FractalTest
import Mathlib.Analysis.Normed.Group.Constructions

/-! A direct Bernstein approximation on the probability simplex, using
the certified finite Chebyshev bound, instead of an abstract polynomial
approximation premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter Set
open scoped BigOperators Topology
namespace FractalTimeGrouping
open FractalEmpirical FractalTest
variable {V:Type*} [Fintype V] [DecidableEq V]

def box : Set (V→ℝ) := Icc 0 1

lemma prob_vector_box (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1):p∈box :=
  ⟨hp,fun v=>p_le_one p hp hs v⟩

lemma empirical_box {n:ℕ} (w:Fin n→V) : (fun v=>empirical v w)∈box := by
  constructor
  · intro v; exact empirical_nonneg' _ _
  · intro v
    unfold empirical
    by_cases hn:n=0
    · subst n; simp
    · have hN : (0:ℝ)<Fintype.card (Fin n):=by simp; omega
      apply (div_le_one hN).2
      calc
        (∑ i,FractalEmpirical.indicator v (w i)) ≤ ∑ _:Fin n,(1:ℝ) :=
          sum_le_sum fun i _=>by unfold FractalEmpirical.indicator; split <;> norm_num
        _ = _ := by simp

def bernstein (F:(V→ℝ)→ℝ) (m:ℕ) (p:V→ℝ):ℝ :=
  ∑ a:Fin m→V,prob p a*F (fun v=>empirical v a)

lemma bernstein_cont (F:(V→ℝ)→ℝ) (m:ℕ) : Continuous (bernstein F m) := by
  unfold bernstein prob
  fun_prop

theorem bernstein_uniform (F:(V→ℝ)→ℝ) (hF:Continuous F) (ε:ℝ) (hε:0<ε) :
    ∃ m:ℕ,0<m ∧ ∀ p:V→ℝ,(∀ v,0≤p v)→(∑ v,p v=1)→
      |bernstein F m p-F p|≤ε := by
  have hcompact : IsCompact (box (V:=V)) := isCompact_Icc
  have hnon : (box (V:=V)).Nonempty := ⟨0,by exact ⟨le_rfl,fun i=>zero_le_one⟩⟩
  obtain ⟨q,hq,hM⟩ := hcompact.exists_isMaxOn hnon (hF.abs.continuousOn)
  let M:=|F q|+1
  have hMpos:0<M:=by dsimp [M]; positivity
  have hbound (p:V→ℝ) (hp:p∈box) : |F p|≤M :=
    (hM hp).trans (by dsimp [M]; linarith)
  have huni := hcompact.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ,hδ,hclose⟩:=Metric.uniformContinuousOn_iff.mp huni (ε/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*M*(Fintype.card V:ℝ)/(δ^2*(ε/2))+1)
  have hmpos:0<m:=by
    have h0 : 0≤2*M*(Fintype.card V:ℝ)/(δ^2*(ε/2)) := by positivity
    by_contra! h
    have hm0:m=0:=by omega
    rw [hm0] at hm
    norm_num at hm
    linarith
  refine ⟨m,hmpos,?_⟩
  intro p hp hs
  let B : Set (Fin m→V) := (near p δ)ᶜ
  have hmass:=target_exterior_bound (K:=Fin m) p hp hs (by simp; omega) δ hδ
  change mass p B≤_ at hmass
  have hsum : ∑ a:Fin m→V,prob p a=1 := by
    have h:=expect_one (K:=Fin m) p hs
    unfold FractalEmpirical.expect at h
    have hi : @Pi.instFintype (Fin m) (fun _=>V) (Classical.decEq _) _ _ =
      (inferInstance : Fintype (Fin m→V)):=Subsingleton.elim _ _
    rw [hi] at h
    simpa using h
  have herror : ∀ a:Fin m→V, |F (fun v=>empirical v a)-F p|≤ε/2+
      (if a∈B then 2*M else 0) := by
    intro a
    by_cases ha:a∈B
    · rw [if_pos ha]
      have h1:=hbound _ (empirical_box a)
      have h2:=hbound _ (prob_vector_box p hp hs)
      have ht : |F (fun v=>empirical v a)-F p| ≤ |F (fun v=>empirical v a)|+|F p| := by
        simpa using abs_sub_le (F (fun v=>empirical v a)) 0 (F p)
      linarith
    · rw [if_neg ha,add_zero]
      have hn: a∈near p δ := by simpa [B] using ha
      have hd:dist (fun v=>empirical v a) p<δ := by
        rw [dist_eq_norm,pi_norm_lt_iff hδ]
        intro v
        simpa [Real.norm_eq_abs] using hn v
      have h := hclose _ (empirical_box a) _ (prob_vector_box p hp hs) hd
      simpa only [Real.dist_eq] using h.le
  unfold bernstein
  rw [←one_mul (F p),←hsum,sum_mul,←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul,abs_of_nonneg (prob_nonneg p hp _)]
  apply le_trans (sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (herror a) (prob_nonneg p hp a))
  simp_rw [mul_add,sum_add_distrib,←sum_mul,hsum,one_mul]
  have hbad : (∑ a:Fin m→V,prob p a * (if a∈B then 2*M else 0)) =
      2*M*mass p B := by
    unfold mass FractalEmpirical.expect
    rw [mul_sum]
    have hi : @Pi.instFintype (Fin m) (fun _=>V) (Classical.decEq _) _ _ =
      (inferInstance : Fintype (Fin m→V)):=Subsingleton.elim _ _
    rw [hi]
    apply sum_congr rfl
    intro a _
    by_cases h:a∈B <;> simp [h] <;> ring
  rw [hbad]
  have hB : 2*M*mass p B ≤ ε/2 := by
    apply (mul_le_mul_of_nonneg_left hmass (by positivity)).trans
    simp only [Fintype.card_fin]
    have hd:0<(m:ℝ)*δ^2:=by positivity
    rw [←mul_div_assoc,div_le_iff₀ hd]
    have hmt:2*M*(Fintype.card V:ℝ)<(m:ℝ)*(δ^2*(ε/2)) := by
      have hh : 2*M*(Fintype.card V:ℝ)/(δ^2*(ε/2))<(m:ℝ) := by linarith
      exact (div_lt_iff₀ (by positivity)).mp hh
    nlinarith
  linarith

#print axioms bernstein_uniform
end FractalTimeGrouping
