import FractalForce
import FractalOddWitness

noncomputable section
open Finset Filter FractalPhysical FractalCesaro FractalC4Gap Real MeasureTheory
open scoped Topology
namespace FractalSwitch
variable {n : ℕ}

theorem prob_cont (d : Fin n → Bool) (x y : Word n) :
    Continuous (fun t => quantum d t x y) := by
  simp_rw [physical_prob,probAt,amplitude,phase]
  fun_prop

lemma integral_freq (d : Fin n → Bool) (u : Word n) :
    ∃ z : ℤ, newEnergy d u = (z:ℝ) := by
  have h (i : Fin n) : ∃ z : ℤ, c4Lam (u i) = (z:ℝ) := by
    refine ⟨(![3,1,1,-1] : Fin 4 → ℤ) (u i),?_⟩
    generalize u i = j; fin_cases j <;> norm_num [c4Lam]
  have g (i : Fin n) : ∃ z : ℤ, eig (d i) (u i) = (z:ℝ) := by
    refine ⟨(if d i then (![1,1,-1,-1] : Fin 4 → ℤ) else ![1,-1,-1,1]) (u i),?_⟩
    generalize u i = j; generalize d i = b
    cases b <;> fin_cases j <;> norm_num [eig,sign,flip]
  choose a ha using h
  choose b hb using g
  refine ⟨(∏ i,a i)-1+∏ i,b i,?_⟩
  simp [newEnergy,energy,shiftSign,ha,hb]

theorem prob_period (d : Fin n → Bool) (x y : Word n) :
    Function.Periodic (fun t => quantum d t x y) (2*π) := by
  intro t
  simp only [physical_prob,probAt,amplitude]
  refine congrArg (fun z : ℂ => Complex.normSq z) ?_
  apply sum_congr rfl
  intro u _
  obtain ⟨z,h⟩ := integral_freq d u
  have hh : phase (z:ℝ) (2*π) = 1 := by
    unfold phase
    push_cast
    rw [show Complex.I * (z:ℂ) * (2*π:ℂ) = z * (2*π*Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h]
  have hd : phase (z:ℝ) (t + 2*π) = phase (z:ℝ) t * phase (z:ℝ) (2*π) := by
    simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [hd,hh,mul_one]

lemma compact_period (f : ℝ → ℝ) (hp : Function.Periodic f (2*π)) (t : ℝ) :
    ∃ y ∈ Set.Icc 0 (2*π), f t = f y := by
  obtain ⟨y,hy,h⟩ := hp.exists_mem_Ico (by positivity) t 0
  rw [zero_add] at hy
  exact ⟨y,⟨hy.1,hy.2.le⟩,h⟩

lemma prob_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : Fin n → Bool)
    (x y : Word n) : Integrable (fun t => quantum d t x y) μ := by
  have hc := prob_cont d x y
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2*π)).exists_bound_of_continuousOn
    hc.continuousOn
  apply Integrable.of_bound hc.aestronglyMeasurable B
  apply ae_of_all
  intro t
  obtain ⟨z,hz,e⟩ := compact_period _ (prob_period d x y) t
  rw [e]
  exact hB z hz

lemma separate (g f : ℝ → ℝ) (hg : Continuous g) (hf : Continuous f)
    (pg : Function.Periodic g (2*π)) (pf : Function.Periodic f (2*π))
    (hn : ∀ t, 0 ≤ g t) (h : ∀ t, g t = 0 → 0 < f t) :
    ∃ A ε : ℝ, 0 < ε ∧ ∀ t, ε ≤ A*g t + f t := by
  let I := Set.Icc 0 (2*π)
  have hi : IsCompact I := isCompact_Icc
  obtain ⟨B,hB⟩ := hi.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨δ,hδ,hb⟩ := (hi.inter_right (isClosed_le hf continuous_const :
    IsClosed {t | f t ≤ 0})).exists_forall_le' hg.continuousOn (a:=0) (by
      intro t ht
      exact lt_of_le_of_ne (hn t) (fun e => (not_lt.mpr ht.2) (h t e.symm)))
  let A := (|B|+1)/δ
  have hA : 0 < A := by unfold A; positivity
  have hl : ∀ t ∈ I, 0 < A*g t + f t := by
    intro t ht
    rcases le_or_gt (f t) 0 with he|he
    · have hg' := mul_le_mul_of_nonneg_left (hb t ⟨ht,he⟩) hA.le
      rw [show A*δ = |B|+1 from div_mul_cancel₀ _ hδ.ne'] at hg'
      have hh := hB t ht
      rw [Real.norm_eq_abs] at hh
      linarith [(abs_le.mp hh).1,le_abs_self B]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hA.le (hn _)) he
  obtain ⟨ε,hε,he⟩ := hi.exists_forall_le' (f:=fun t => A*g t + f t)
    (by fun_prop) hl
  refine ⟨A,ε,hε,fun t => ?_⟩
  obtain ⟨z,hz,e⟩ := compact_period (fun t => A*g t + f t)
    (fun t => by dsimp only; rw [pg t,pf t]) t
  exact (he z hz).trans_eq e.symm

def flat (n : ℕ) := (1/4:ℝ)^n
def orientation (n : ℕ) : ℝ := if (-1:ℝ)^n = 1 then 1 else -1
def score (j : Fin n) (A : ℝ) (P : Word n → Word n → ℝ) :=
  A * (∑ y, flip (y j) * P 0 y) + orientation n * (P 0 0 - flat n)

theorem odd_separator (j : Fin (n+1)) (hj : j ≠ 0) :
    ∃ A ε : ℝ, 0 < ε ∧ ∀ t, ε ≤ score j A (quantum (minus n) t) := by
  let d := minus n
  let g := bias j d
  let f := fun t => orientation (n+1) * (quantum d t 0 0 - flat (n+1))
  have hd : d j = false := by simp [d,minus,hj]
  have hg (t : ℝ) : (1/4:ℝ)^(n+1)*cos (2*t)^2 ≤ g t := forced j d hd t
  have hc : Continuous g := by
    unfold g bias
    exact continuous_finsetSum _ fun y _ => continuous_const.mul (prob_cont d 0 y)
  have hfc : Continuous f := continuous_const.mul ((prob_cont d 0 0).sub continuous_const)
  have pg : Function.Periodic g (2*π) := by
    intro t
    unfold g bias
    exact sum_congr rfl fun y _ => congrArg (fun z => flip (y j)*z) (prob_period d 0 y t)
  have pf : Function.Periodic f (2*π) := by intro t; unfold f; exact congrArg (fun z => orientation (n+1)*(z-flat (n+1))) (prob_period d 0 0 t)
  apply separate g f hc hfc pg pf (fun t => le_trans (by positivity) (hg t))
  intro t ht
  have hclock : Clock t := by
    rw [clock_cos]
    by_contra hh
    exact (not_lt.mpr ((hg t).trans_eq ht)) (by positivity)
  unfold f d orientation flat
  rw [minus_witness hclock]
  split <;> nlinarith [show 0 < (1/4:ℝ)^(n+1) by positivity]

#print axioms prob_period
#print axioms prob_integrable
#print axioms separate
#print axioms odd_separator
end FractalSwitch
