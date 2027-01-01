import FractalArithmeticSmoothProbability
import FractalTimeLawMoments
import FractalArithmeticWeightedAC
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
namespace FractalArithmetic
open FractalTimeGrouping FractalFiniteInfo FractalCesaro
set_option maxHeartbeats 1000000

def smoothProbDensity (g:ℝ→ℝ):Prop :=
  HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ Integrable g ∧ (∀t,0≤g t) ∧ (∫ t,g t=1)

def densityLaw (g:ℝ→ℝ):Measure ℝ := volume.withDensity (fun t=>ENNReal.ofReal (g t))

theorem densityLaw_probability (g:ℝ→ℝ) (hg:smoothProbDensity g):
    IsProbabilityMeasure (densityLaw g) := by
  rw [isProbabilityMeasure_iff,densityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal hg.2.2.1 (ae_of_all _ hg.2.2.2.1),hg.2.2.2.2,ENNReal.ofReal_one]

theorem densityLaw_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g:ℝ→ℝ) (hg:smoothProbDensity g) (h:ℝ→E):
    ∫ t,h t ∂densityLaw g=∫ t,g t • h t := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul (hg.2.1.continuous.measurable.ennreal_ofReal)
    (ae_of_all _ fun t=>ENNReal.ofReal_lt_top) h]
  simp_rw [ENNReal.toReal_ofReal (hg.2.2.2.1 _)]

theorem densityLaw_kernel (g:ℝ→ℝ) (hg:smoothProbDensity g) (u:ℝ):
    timingChar (densityLaw g) u=weightedKernel g u := by
  unfold timingChar weightedKernel
  rw [densityLaw_integral g hg]
  rfl

theorem densityLaw_quantitative (g:ℝ→ℝ) (hg:smoothProbDensity g):
    ∃ C:ℝ,0≤C ∧
      (∀ u,‖timingChar (densityLaw g) u-1‖≤C*|u|) ∧
      (∀ u,|u| *‖timingChar (densityLaw g) u‖≤C) := by
  obtain ⟨Cs,hCs,hs⟩:=smooth_kernel_slow g hg.1 hg.2.1.continuous
  obtain ⟨Cf,hCf,hf⟩:=smooth_kernel_fast g hg.1 hg.2.1
  have h0:weightedKernel g 0=1:=by rw [weightedKernel_zero,hg.2.2.2.2]; norm_num
  refine ⟨Cs+Cf,by positivity,?_,?_⟩
  · intro u
    rw [densityLaw_kernel g hg,←h0]
    exact (hs u).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro u
    rw [densityLaw_kernel g hg]
    exact (hf u).trans (by linarith)

theorem rnDensity_mass (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    ∫ t,(ν.rnDeriv volume t).toReal=1 := by
  rw [Measure.integral_toReal_rnDeriv hac,measureReal_def,measure_univ,ENNReal.toReal_one]

theorem smoothLaw_approx (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (ε:ℝ) (hε:0<ε):
    ∃ g,smoothProbDensity g ∧ (∫ t,|(ν.rnDeriv volume t).toReal-g t|)<ε := by
  obtain ⟨g,hc,hd,hgi,hgp,hgm,herr⟩:=positive_smooth_probability_approx _
    (rnDensity_integrable ν hac) (fun _=>ENNReal.toReal_nonneg) (rnDensity_mass ν hac) ε hε
  exact ⟨g,⟨hc,hd,hgi,hgp,hgm⟩,herr⟩

theorem bounded_weighted_integral_stability (f g:ℝ→ℝ) (hf:Integrable f) (hg:Integrable g)
    (h:ℝ→ℝ) (hh:Measurable h) (M:ℝ) (hM:0≤M) (hbound:∀t,|h t|≤M):
    |(∫ t,f t*h t)-(∫ t,g t*h t)|≤M*∫ t,|f t-g t| := by
  have hi (q:ℝ→ℝ) (hq:Integrable q):Integrable (fun t=>q t*h t):=by
    apply (hq.norm.mul_const M).mono' (hq.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    filter_upwards [] with t
    change ‖q t*h t‖≤‖q t‖*M
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbound t) (abs_nonneg _)
  rw [←integral_sub (hi f hf) (hi g hg)]
  calc
    _≤∫ t,|f t*h t-g t*h t|:=by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f:=fun t=>f t*h t-g t*h t))
    _≤∫ t,M*|f t-g t|:=by
      have hq:Integrable (fun t=>f t-g t):=hf.sub hg
      apply integral_mono ((hi f hf).sub (hi g hg)).abs (hq.abs.const_mul M)
      intro t
      change |f t*h t-g t*h t|≤M*|f t-g t|
      rw [←sub_mul,abs_mul,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hbound t) (abs_nonneg _)
    _=_:=integral_const_mul _ _

theorem bounded_law_integral_stability (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (g:ℝ→ℝ) (hg:smoothProbDensity g) (h:ℝ→ℝ) (hh:Measurable h)
    (M:ℝ) (hM:0≤M) (hbound:∀ t,|h t|≤M):
    |(∫ t,h t ∂ν)-(∫ t,h t ∂densityLaw g)|≤M*∫ t,|(ν.rnDeriv volume t).toReal-g t| := by
  rw [←integral_toReal_rnDeriv_mul hac,densityLaw_integral g hg]
  exact bounded_weighted_integral_stability _ g (rnDensity_integrable ν hac) hg.2.2.1 h hh M hM hbound

/-- Bounded triangular arrays have uniform expectation stability under
clock-law L1 approximation; no dimension-dependent norm estimate. -/
theorem ac_bounded_expectation_transfer (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (H:ℕ→ℝ→ℝ) (hH:∀ n,Measurable (H n)) (M:ℝ) (hM:0≤M) (hb:∀ n t,|H n t|≤M)
    (L:ℝ) (hgood:∀ g,smoothProbDensity g→
      Tendsto (fun n=>∫ t,H n t ∂densityLaw g) atTop (𝓝 L)):
    Tendsto (fun n=>∫ t,H n t ∂ν) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g,hg,hfg⟩:=smoothLaw_approx ν hac (ε/(2*(M+1))) (by positivity)
  have hh:=hgood g hg
  rw [Metric.tendsto_atTop] at hh
  obtain ⟨N,hN⟩:=hh (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have herr:=bounded_law_integral_stability ν hac g hg (H n) (hH n) M hM (hb n)
  have herr' : M*(∫ t,|(ν.rnDeriv volume t).toReal-g t|)<ε/2:=by
    calc
      _≤(M+1)*(∫ t,|(ν.rnDeriv volume t).toReal-g t|):=mul_le_mul_of_nonneg_right (by linarith)
        (integral_nonneg fun t=>abs_nonneg _)
      _<(M+1)*(ε/(2*(M+1))):=mul_lt_mul_of_pos_left hfg (by linarith)
      _=ε/2:=by field_simp
  have h := dist_triangle (∫ t,H n t ∂ν) (∫ t,H n t ∂densityLaw g) L
  simp only [Real.dist_eq] at h ⊢
  have hh':|(∫ t,H n t ∂densityLaw g)-L|<ε/2:=by simpa [Real.dist_eq] using hN n hn
  linarith

/-- General event probability transfer, hence convergence in probability
for any triangular family of measurable deviation events. -/
theorem ac_events_probability_transfer (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (A:ℕ→Set ℝ) (hA:∀ n,MeasurableSet (A n)) (L:ℝ)
    (hgood:∀ g,smoothProbDensity g→Tendsto (fun n=>(densityLaw g).real (A n)) atTop (𝓝 L)):
    Tendsto (fun n=>ν.real (A n)) atTop (𝓝 L) := by
  let H := fun n=>Set.indicator (A n) (fun _:ℝ=>(1:ℝ))
  have hH (n:ℕ):Measurable (H n):=measurable_const.indicator (hA n)
  have hb (n:ℕ) (t:ℝ):|H n t|≤1:=by unfold H; by_cases ht:t∈A n <;> simp [ht]
  have he (μ:Measure ℝ) (n:ℕ):∫ t,H n t ∂μ=μ.real (A n):=by
    unfold H; rw [integral_indicator_const _ (hA n),smul_eq_mul,mul_one]
  have hgood' (g:ℝ→ℝ) (hg:smoothProbDensity g):Tendsto (fun n=>∫ t,H n t ∂densityLaw g) atTop (𝓝 L):=by
    simpa only [he] using hgood g hg
  simpa only [he] using ac_bounded_expectation_transfer ν hac H hH 1 zero_le_one hb L hgood'

#print axioms densityLaw_probability
#print axioms densityLaw_quantitative
#print axioms smoothLaw_approx
#print axioms ac_bounded_expectation_transfer
#print axioms ac_events_probability_transfer
end FractalArithmetic
