import FractalTimeSlowEntropy
import FractalTimeCriticalSpatialTV
import FractalFiniteInfoEntropyTruncation
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Finset Filter
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalTimeCLT
open FractalEntropyFinite FractalInformationBounds
theorem entropy_subprob_partition [Fintype W] [Nonempty W] (p cost:W→ℝ)
    (hp:∀ i,0≤p i) :
    entropy p ≤ Real.negMulLog (∑ i,p i)+(∑ i,p i)*Real.log (partition cost)+∑ i,p i*cost i := by
  let m:=∑ i,p i
  have hm:0≤m:=sum_nonneg fun i _=>hp i
  by_cases h:m=0
  · have hz:∀ i,p i=0:=fun i=>(sum_eq_zero_iff_of_nonneg (fun i _=>hp i)).mp h i (mem_univ i)
    simp [entropy,hz]
  · have hm0:0<m:=lt_of_le_of_ne hm (Ne.symm h)
    let q:W→ℝ:=fun i=>p i/m
    have hq:∀ i,0≤q i:=fun i=>div_nonneg (hp i) hm
    have hs:∑ i,q i=1:=by unfold q; rw [←sum_div]; exact div_self h
    have hE:p=fun i=>m*q i:=by funext i; dsimp [q]; field_simp
    have hb:=entropy_le_log_partition q cost hq hs
    have he:entropy p=Real.negMulLog m+m*entropy q:=by
      rw [hE,entropy_scale,hs,one_mul]
    have hc:m*(∑ i,q i*cost i)=∑ i,p i*cost i:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      change m*(p i/m*cost i)=_
      field_simp
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hb hm
    rw [mul_add,hc] at hh
    linarith

theorem mismatch_upper {K V:Type*} [Fintype K] [Fintype V] [DecidableEq V] (x y:K→V):
    mismatch x y≤Fintype.card K := by
  unfold mismatch
  calc
    _≤∑ _i:K,(1:ℝ) := sum_le_sum fun i _=>by split_ifs <;> norm_num
    _=_:=by simp

theorem hamming_expected_fraction_bound {V:Type*} [Fintype V] [DecidableEq V]
    (n:ℕ) (hn:0<n) (x:Fin n→V) (p:(Fin n→V)→ℝ) (hp:∀ y,0≤p y)
    (hs:∑ y,p y≤1) (δ:ℝ) (hδ:0≤δ) :
    (∑ y,p y*mismatch x y)/(n:ℝ)≤δ+eventMass p (fun y=>¬mismatch x y≤(n:ℝ)*δ) := by
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have hh:(∑ y,p y*mismatch x y)≤
      ∑ y, (p y*((n:ℝ)*δ)+(if ¬mismatch x y≤(n:ℝ)*δ then (n:ℝ)*p y else 0)) := by
    apply sum_le_sum
    intro y _
    by_cases h:mismatch x y≤(n:ℝ)*δ
    · rw [if_neg (not_not.mpr h),add_zero]
      exact mul_le_mul_of_nonneg_left h (hp y)
    · rw [if_pos h]
      have hm:=mismatch_upper x y
      simp only [Fintype.card_fin] at hm
      nlinarith [mul_le_mul_of_nonneg_left hm (hp y),mul_nonneg (hp y) (mul_nonneg hn'.le hδ)]
  rw [sum_add_distrib,←sum_mul] at hh
  have he:(∑ y,if ¬mismatch x y≤(n:ℝ)*δ then (n:ℝ)*p y else 0) =
    (n:ℝ)*eventMass p (fun y=>¬mismatch x y≤(n:ℝ)*δ) := by
    unfold eventMass
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases h:mismatch x y≤(n:ℝ)*δ <;> simp [h]
  rw [he] at hh
  apply (div_le_iff₀ hn').2
  nlinarith [mul_le_mul_of_nonneg_right hs (mul_nonneg hn'.le hδ)]

#print axioms entropy_subprob_partition
#print axioms mismatch_upper
#print axioms hamming_expected_fraction_bound
theorem hamming_subprob_entropy_zero {V:Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (x:(n:ℕ)→Fin n→V) (p:(n:ℕ)→(Fin n→V)→ℝ)
    (hp:∀ n y,0≤p n y) (hs:∀ n,∑ y,p n y≤1)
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
  obtain ⟨L,hL⟩:=Metric.tendsto_atTop.mp hlim (ε/3) (by linarith)
  let ell:=max L 1
  have hell:0<ell:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog:Real.log (1+(m-1)*Real.exp (-ell))<ε/3 := by
    have hh:=hL ell (le_max_left _ _)
    rw [Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have hlog0:0≤Real.log (1+(m-1)*Real.exp (-ell)) := by
    apply Real.log_nonneg
    linarith [mul_nonneg (sub_nonneg.mpr hm1) (Real.exp_pos (-ell)).le]
  have hcost:=hm.const_mul ell
  simp only [mul_zero] at hcost
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hcost (ε/3) (by linarith)
  have hinv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩:=Metric.tendsto_atTop.mp hinv (ε/3) (by linarith)
  refine ⟨max (max N M) 1,fun n hn=>?_⟩
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n from lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn))
  have hq1 (y:Fin n→V):p n y≤1:=by
    exact (single_le_sum (fun y _=>hp n y) (mem_univ y)).trans (hs n)
  have h0:0≤entropy (p n)/(n:ℝ):=div_nonneg (entropy_nonneg _ (hp n) hq1) hnp.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  have he:=entropy_subprob_partition (p n) (fun y=>ell*mismatch (x n) y) (hp n)
  have hpart:=hamming_partition (x n) ell
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)) := Subsingleton.elim _ _
  rw [hf] at hpart
  rw [hpart,Fintype.card_fin,Real.log_pow] at he
  simp_rw [show ∀ y:Fin n→V,p n y*(ell*mismatch (x n) y)=ell*(p n y*mismatch (x n) y) from fun y=>by ring,←mul_sum] at he
  have hh:=hN n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  rw [Real.dist_eq,sub_zero] at hh
  have hhi:ell*((∑ y,p n y*mismatch (x n) y)/(n:ℝ))<ε/3:=(le_abs_self _).trans_lt hh
  have hMi:=hM n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (inv_nonneg.mpr hnp.le)] at hMi
  have hmass:0≤∑ y,p n y:=sum_nonneg fun y _=>hp n y
  have hb:Real.negMulLog (∑ y,p n y)≤1:=by linarith [Real.negMulLog_le_one_sub_self hmass]
  have hc:(∑ y,p n y)*((n:ℝ)*Real.log (1+(m-1)*Real.exp (-ell)))≤
      (n:ℝ)*Real.log (1+(m-1)*Real.exp (-ell)) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs n) (mul_nonneg hnp.le hlog0)
  have hbound:entropy (p n)/(n:ℝ)≤(n:ℝ)⁻¹+Real.log (1+(m-1)*Real.exp (-ell))+
      ell*((∑ y,p n y*mismatch (x n) y)/(n:ℝ)) := by
    apply (div_le_iff₀ hnp).2
    dsimp [m] at *
    calc
      _≤1+(n:ℝ)*Real.log (1+((Fintype.card V:ℝ)-1)*Real.exp (-ell))+ell*∑ y,p n y*mismatch (x n) y:=by linarith
      _=_:=by field_simp
  linarith

#print axioms hamming_subprob_entropy_zero
end FractalTimeCLT
