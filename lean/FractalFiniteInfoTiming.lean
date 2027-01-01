import FractalFiniteInfoPurity
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Actual absolutely continuous observation laws: no regularity or
decay rate of the density is assumed. The characteristic kernel is
continuous at zero and vanishes at both signs of infinity by
the Riemann-Lebesgue lemma and Radon-Nikodym decomposition. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators Topology FourierTransform
namespace FractalFiniteInfo
open FractalCesaro
set_option maxHeartbeats 1000000

lemma timingChar_eq_charFun (ν:Measure ℝ) (u:ℝ) : timingChar ν u=charFun ν u := by
  rw [timingChar,charFun_apply_real]
  apply integral_congr_ae
  filter_upwards with v
  unfold phase
  congr 1
  ring

theorem timingChar_continuous (ν:Measure ℝ) [IsFiniteMeasure ν] :
    Continuous (timingChar ν) := by
  simp only [funext (timingChar_eq_charFun ν)]
  exact continuous_charFun

theorem timingChar_tendsto_zero (ν:Measure ℝ) [IsFiniteMeasure ν]
    (hac:ν ≪ volume) :
    Tendsto (timingChar ν) (cocompact ℝ) (𝓝 0) := by
  let f:ℝ→ℂ := fun t=>((ν.rnDeriv volume t).toReal:ℂ)
  have he (u:ℝ) : timingChar ν u=𝓕 f (-u/(2*Real.pi)) := by
    rw [timingChar,←integral_rnDeriv_smul hac,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with t
    unfold phase f
    rw [Complex.real_smul,smul_eq_mul]
    have hphase : Complex.I * (u:ℂ) * (t:ℂ)=(((-2*Real.pi*t*(-u/(2*Real.pi)):ℝ):ℂ))*Complex.I := by
      push_cast
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [hphase]
    ring
  have hscale : Tendsto (fun u:ℝ=> -u/(2*Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop 0
    have h:= (tendsto_norm_cocompact_atTop (E:=ℝ)).atTop_div_const (show 0 < 2*Real.pi by positivity)
    simpa [Real.dist_eq,Real.norm_eq_abs,abs_div,abs_of_pos (show 0<2*Real.pi by positivity)] using h
  rw [funext he]
  exact (Real.zero_at_infty_fourier f).comp hscale

theorem timingChar_small (ν:Measure ℝ) [IsProbabilityMeasure ν] (ε:ℝ) (hε:0<ε) :
    ∃ u:ℝ, 0<u ∧ ∀ x, |x|≤u→‖timingChar ν x-1‖≤ε := by
  have hcont:= (timingChar_continuous ν).continuousAt (x:=0)
  change Tendsto (timingChar ν) (𝓝 0) (𝓝 (timingChar ν 0)) at hcont
  rw [timingChar_zero] at hcont
  have hh := Metric.tendsto_nhds.mp hcont ε hε
  rw [Metric.eventually_nhds_iff] at hh
  obtain ⟨u,hu,h⟩:=hh
  refine ⟨u/2,by positivity,?_⟩
  intro x hx
  have hn := h (show dist x 0<u by rw [Real.dist_eq,sub_zero]; linarith)
  simpa [dist_eq_norm] using hn.le

theorem timingChar_large (ν:Measure ℝ) [IsFiniteMeasure ν]
    (hac:ν ≪ volume) (ε:ℝ) (hε:0<ε) :
    ∃ v:ℝ, 0<v ∧ ∀ x, v≤|x|→‖timingChar ν x‖≤ε := by
  have ht:= timingChar_tendsto_zero ν hac
  have h:= Metric.tendsto_nhds.mp ht ε hε
  rw [←comap_dist_left_atTop_eq_cocompact (0:ℝ),eventually_comap, eventually_atTop] at h
  obtain ⟨v,hv⟩:=h
  refine ⟨max 1 v,by positivity,?_⟩
  intro x hx
  have h' := hv (dist (0:ℝ) x) (by simpa [Real.dist_eq,zero_sub,abs_neg] using (le_max_right 1 v).trans hx) x rfl
  simpa [dist_eq_norm] using h'.le

#print axioms timingChar_continuous
#print axioms timingChar_tendsto_zero
#print axioms timingChar_small
#print axioms timingChar_large
end FractalFiniteInfo
