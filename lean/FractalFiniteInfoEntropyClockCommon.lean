import FractalFiniteInfoEntropyClockTransfer
import FractalArithmeticClockApprox

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite FractalIIDMoments FractalTimeCLT
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

lemma densityLaw_prob_general (f:ℝ→ℝ) (hf:Integrable f) (hp:∀ t,0≤f t) (hm:∫ t,f t=1):
    IsProbabilityMeasure (densityLaw f) := by
  rw [isProbabilityMeasure_iff,densityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hp),hm,ENNReal.ofReal_one]

lemma densityLaw_mix (f g:ℝ→ℝ) (hf:Measurable f) (hg:Measurable g)
    (hfp:∀ t,0≤f t) (hgp:∀ t,0≤g t) (δ:ℝ) (hd:0≤δ) (hd1:δ≤1):
    densityLaw (fun t=>(1-δ)*f t+δ*g t)=binaryClock (densityLaw f) (densityLaw g) δ := by
  unfold densityLaw binaryClock
  have h1:∀ t,ENNReal.ofReal ((1-δ)*f t+δ*g t)=
      ENNReal.ofReal (1-δ)*ENNReal.ofReal (f t)+ENNReal.ofReal δ*ENNReal.ofReal (g t):=fun t=>by
    rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hd1) (hfp t)) (mul_nonneg hd (hgp t)),ENNReal.ofReal_mul (sub_nonneg.mpr hd1),ENNReal.ofReal_mul hd]
  simp_rw [h1]
  ext S hS
  simp only [Measure.add_apply,Measure.smul_apply,withDensity_apply _ hS]
  have H := lintegral_add_left (μ:=volume.restrict S)
    (f:=fun t=>ENNReal.ofReal (1-δ)*ENNReal.ofReal (f t))
    (measurable_const.mul hf.ennreal_ofReal) (fun t=>ENNReal.ofReal δ*ENNReal.ofReal (g t))
  rw [lintegral_const_mul _ hf.ennreal_ofReal,lintegral_const_mul _ hg.ennreal_ofReal] at H
  exact H


lemma rnDensity_law (ν:ProbabilityMeasure ℝ) (hac:(ν:Measure ℝ) ≪ volume):
    densityLaw (fun t=>((ν:Measure ℝ).rnDeriv volume t).toReal)=(ν:Measure ℝ):=by
  unfold densityLaw
  apply Eq.trans _ (Measure.withDensity_rnDeriv_eq _ _ hac)
  apply withDensity_congr_ae
  filter_upwards [(ν:Measure ℝ).rnDeriv_ne_top volume] with t ht
  exact ENNReal.ofReal_toReal ht

/-- Explicit common mass for nonnegative unit densities. Slightly reduce
the pointwise minimum to make all three residual probabilities well
defined even when the two original densities agree. -/
theorem density_commonMass (f g:ℝ→ℝ) (hf:Measurable f) (hg:Measurable g)
    (hfi:Integrable f) (hgi:Integrable g) (hfp:∀ t,0≤f t) (hgp:∀ t,0≤g t)
    (hfm:∫ t,f t=1) (hgm:∫ t,g t=1)
    (ε:ℝ) (hε:0<ε) (hε1:ε<1) (hfg:(∫ t,|f t-g t|)<ε/2):
    ∃ (μ κ τ:ProbabilityMeasure ℝ) (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1),
      δ<ε ∧ (densityLaw f:Measure ℝ)=(probBinary μ κ δ hδ hδ1:Measure ℝ) ∧
      (densityLaw g:Measure ℝ)=(probBinary μ τ δ hδ hδ1:Measure ℝ) := by
  let h:ℝ→ℝ:=fun t=>min (f t) (g t)
  have hh:Measurable h:=hf.min hg
  have hhp:∀ t,0≤h t:=fun t=>le_min (hfp t) (hgp t)
  have hhi:Integrable h:=hfi.mono' hh.aestronglyMeasurable (ae_of_all _ fun t=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hhp t)]; exact min_le_left _ _)
  have hhm:(∫ t,h t)≤1:=by
    rw [←hfm]; exact integral_mono hhi hfi (fun t=>min_le_left _ _)
  have hlower:1-ε/2<∫ t,h t:=by
    have H: (∫ t,f t-h t)≤∫ t,|f t-g t|:=by
      apply integral_mono (hfi.sub hhi) ((hfi.sub hgi).abs)
      intro t
      change f t-min (f t) (g t)≤|f t-g t|
      by_cases ht:f t≤g t
      · rw [min_eq_left ht,sub_self]; exact abs_nonneg _
      · rw [min_eq_right (le_of_not_ge ht),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ht))]
    rw [integral_sub hfi hhi,hfm] at H
    linarith
  let m:ℝ→ℝ:=fun t=>(1-ε/2)*h t
  let a:=∫ t,m t
  let δ:=1-a
  have haEq:a=(1-ε/2)*(∫ t,h t):=integral_const_mul _ _
  have ha:0<a:=by rw [haEq]; apply mul_pos <;> linarith
  have ha1:a<1:=by
    rw [haEq]; calc
      _≤(1-ε/2)*1:=mul_le_mul_of_nonneg_left hhm (by linarith)
      _<1:=by linarith
  have hd:0<δ:=by dsimp [δ]; linarith
  have hd1:δ≤1:=by dsimp [δ]; linarith
  have hde:δ<ε:=by
    dsimp [δ]; rw [haEq]
    have H:=mul_lt_mul_of_pos_left hlower (show 0<1-ε/2 by linarith)
    nlinarith
  have hm:Measurable m:=measurable_const.mul hh
  have hmi:Integrable m:=hhi.const_mul _
  have hmp:∀ t,0≤m t:=fun t=>mul_nonneg (by linarith) (hhp t)
  have hmh:∀ t,m t≤h t:=fun t=>by dsimp [m]; nlinarith [hhp t]
  have hmf:∀ t,m t≤f t:=fun t=>(hmh t).trans (min_le_left _ _)
  have hmg:∀ t,m t≤g t:=fun t=>(hmh t).trans (min_le_right _ _)
  let u:ℝ→ℝ:=fun t=>m t/a
  let v:ℝ→ℝ:=fun t=>(f t-m t)/δ
  let w:ℝ→ℝ:=fun t=>(g t-m t)/δ
  have hu:Measurable u:=hm.div_const _
  have hv:Measurable v:=(hf.sub hm).div_const _
  have hw:Measurable w:=(hg.sub hm).div_const _
  have hup:∀ t,0≤u t:=fun t=>div_nonneg (hmp t) ha.le
  have hvp:∀ t,0≤v t:=fun t=>div_nonneg (sub_nonneg.mpr (hmf t)) hd.le
  have hwp:∀ t,0≤w t:=fun t=>div_nonneg (sub_nonneg.mpr (hmg t)) hd.le
  let μ:ProbabilityMeasure ℝ:=⟨densityLaw u,densityLaw_prob_general u (hmi.div_const _) hup (by unfold u; rw [integral_div]; exact div_self ha.ne')⟩
  let κ:ProbabilityMeasure ℝ:=⟨densityLaw v,densityLaw_prob_general v ((hfi.sub hmi).div_const _) hvp (by unfold v; rw [integral_div,integral_sub hfi hmi,hfm]; exact div_self hd.ne')⟩
  let τ:ProbabilityMeasure ℝ:=⟨densityLaw w,densityLaw_prob_general w ((hgi.sub hmi).div_const _) hwp (by unfold w; rw [integral_div,integral_sub hgi hmi,hgm]; exact div_self hd.ne')⟩
  refine ⟨μ,κ,τ,δ,hd.le,hd1,hde,?_,?_⟩
  · change densityLaw f=binaryClock (densityLaw u) (densityLaw v) δ
    rw [←densityLaw_mix u v hu hv hup hvp δ hd.le hd1]
    congr 1
    funext t
    unfold u v δ
    field_simp [ha.ne',hd.ne']
    ring
  · change densityLaw g=binaryClock (densityLaw u) (densityLaw w) δ
    rw [←densityLaw_mix u w hu hw hup hwp δ hd.le hd1]
    congr 1
    funext t
    unfold u w δ
    field_simp [ha.ne',hd.ne']
    ring

#print axioms density_commonMass
#print axioms rnDensity_law
end FractalFiniteInfoEntropy
