import FractalTimeEntropyTransfer
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Finset Filter
open scoped BigOperators Topology
namespace FractalTimeCLT
open FractalEntropyFinite FractalInformationBounds

theorem hamming_partition {V K:Type*} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype K]
    (x:K→V) (ell:ℝ):
    partition (fun y=>ell*mismatch x y)=
      (1+((Fintype.card V:ℝ)-1)*Real.exp (-ell))^Fintype.card K := by
  have h (y:K→V) : Real.exp (-(ell*mismatch x y))=
      ∏ i:K,if y i=x i then 1 else Real.exp (-ell) := by
    unfold mismatch
    rw [mul_sum,←sum_neg_distrib,Real.exp_sum]
    apply prod_congr rfl
    intro i _
    by_cases hh:y i=x i <;> simp [hh]
  unfold partition
  simp_rw [h]
  rw [←Fintype.prod_sum (fun i:K=>fun v:V=>if v=x i then (1:ℝ) else Real.exp (-ell))]
  have hn (i:K):(∑ v:V,if v=x i then (1:ℝ) else Real.exp (-ell))=
      1+((Fintype.card V:ℝ)-1)*Real.exp (-ell) := by
    rw [←sum_erase_add _ _ (mem_univ (x i))]
    simp only [if_pos rfl]
    have he:(∑ v∈univ.erase (x i),if v=x i then (1:ℝ) else Real.exp (-ell))=
      ∑ _v∈univ.erase (x i),Real.exp (-ell):=by
      apply sum_congr rfl
      intro v hv
      simp [ne_of_mem_erase hv]
    rw [he,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ (x i)),card_univ,
      Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]
    simp
    ring
  simp_rw [hn]
  simp

/-- A sublinear expected Hamming distance to a fixed word forces
vanishing entropy per coordinate. This bypasses any rate or ball count. -/
theorem hamming_entropy_zero {V:Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (x:(n:ℕ)→Fin n→V) (p:(n:ℕ)→(Fin n→V)→ℝ)
    (hp:∀ n y,0≤p n y) (hs:∀ n,∑ y,p n y=1)
    (hm:Tendsto (fun n:ℕ=>(∑ y,p n y*mismatch (x n) y)/(n:ℝ)) atTop (𝓝 0)):
    Tendsto (fun n:ℕ=>entropy (p n)/(n:ℝ)) atTop (𝓝 0) := by
  let m:ℝ:=Fintype.card V
  have hm1:1≤m:=by
    dsimp [m]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ‹Nonempty V›))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim:Tendsto (fun ell:ℝ=>Real.log (1+(m-1)*Real.exp (-ell))) atTop (𝓝 0) := by
    have he:=Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (m-1)
    have h1:=he.const_add (1:ℝ)
    simp only [mul_zero,add_zero] at h1
    have hh:ContinuousAt Real.log (1:ℝ):=Real.continuousAt_log (by norm_num)
    have h':=hh.tendsto.comp h1
    simpa [Function.comp_def] using h'
  have hsmall:=Metric.tendsto_atTop.mp hlim (ε/2) (by linarith)
  obtain ⟨L,hL⟩:=hsmall
  let ell:=max L 1
  have hell:0<ell:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog:Real.log (1+(m-1)*Real.exp (-ell))<ε/2 := by
    have hh:=hL ell (le_max_left _ _)
    rw [Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have hcost:=hm.const_mul ell
  simp only [mul_zero] at hcost
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hcost (ε/2) (by linarith)
  refine ⟨max N 1,fun n hn=>?_⟩
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n from lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
  have hq1 (y:Fin n→V):p n y≤1:=by
    rw [←hs n]
    exact single_le_sum (fun y _=>hp n y) (mem_univ y)
  have h0:0≤entropy (p n)/(n:ℝ):=div_nonneg (entropy_nonneg _ (hp n) hq1) hnp.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  have he:=entropy_le_log_partition (p n) (fun y=>ell*mismatch (x n) y) (hp n) (hs n)
  have hpart:=hamming_partition (x n) ell
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)) := Subsingleton.elim _ _
  rw [hf] at hpart
  rw [hpart, Fintype.card_fin, Real.log_pow] at he
  simp_rw [show ∀ y:Fin n→V,p n y*(ell*mismatch (x n) y)=ell*(p n y*mismatch (x n) y) from fun y=>by ring,←mul_sum] at he
  have hh:=hN n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq,sub_zero] at hh
  have hhi:ell*((∑ y,p n y*mismatch (x n) y)/(n:ℝ))<ε/2:=(le_abs_self _).trans_lt hh
  have hbound:entropy (p n)/(n:ℝ)≤Real.log (1+(m-1)*Real.exp (-ell))+
      ell*((∑ y,p n y*mismatch (x n) y)/(n:ℝ)) := by
    apply (div_le_iff₀ hnp).2
    dsimp [m] at *
    calc
      _≤(n:ℝ)*Real.log (1+((Fintype.card V:ℝ)-1)*Real.exp (-ell))+ell*∑ y,p n y*mismatch (x n) y:=he
      _=_:=by field_simp
  linarith

#print axioms hamming_partition
#print axioms hamming_entropy_zero
end FractalTimeCLT
