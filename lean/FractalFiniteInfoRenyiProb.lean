import FractalFiniteInfoEntropyRenyi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
noncomputable section
open Classical Filter MeasureTheory Set
open scoped Topology ENNReal
namespace FractalFiniteInfoEntropy

/-- The probability-to-expectation step used for all fixed Rényi orders:
bounded normalized entropies converging in probability also converge
in expectation. The bound is eventual, so finitely many initial depths
do not require integrability. -/
theorem bounded_probability_expectation {Ω:Type*} [MeasurableSpace Ω]
    (ν:Measure Ω) [IsProbabilityMeasure ν] (f:ℕ→Ω→ℝ) (L C:ℝ)
    (hf:∀ n,Measurable (f n))
    (hb:∀ᶠ n in atTop, ∀ x,|f n x-L|≤C)
    (h:TendstoInMeasure ν f atTop (fun _=>L)) :
    Tendsto (fun n=>∫ x,f n x ∂ν) atTop (𝓝 L) := by
  have hreal:=tendstoInMeasure_iff_measureReal_norm.mp h
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hδ:0<ε/2:=by positivity
  have hconv: Tendsto (fun n=> C*ν.real {x| ε/2≤|f n x-L|}) atTop (𝓝 0):=by
    simpa [Real.norm_eq_abs] using (hreal (ε/2) hδ).const_mul C
  have hevent:∀ᶠ n in atTop,C*ν.real {x| ε/2≤|f n x-L|}<ε/2:=hconv.eventually (eventually_lt_nhds hδ)
  apply eventually_atTop.1
  filter_upwards [hb,hevent] with n hn hm
  let E: Set Ω:={x|ε/2≤|f n x-L|}
  have hE:MeasurableSet E:=measurableSet_le measurable_const (by simpa [Real.norm_eq_abs] using ((hf n).sub measurable_const).norm)
  have hI:Integrable (fun x=>f n x-L) ν:=
    (integrable_const C).mono' ((hf n).sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hn x)
  have hIabs:=hI.abs
  have hsplit:∫ x,|f n x-L| ∂ν =
      (∫ x in E,|f n x-L| ∂ν)+(∫ x in Eᶜ,|f n x-L| ∂ν):=
    (integral_add_compl hE hIabs).symm
  have h₁:∫ x in E,|f n x-L| ∂ν≤C*ν.real E:=by
    rw [mul_comm C,←smul_eq_mul,←setIntegral_const]
    exact integral_mono_ae hIabs.integrableOn (integrable_const C) (Eventually.of_forall hn)
  have h₂:∫ x in Eᶜ,|f n x-L| ∂ν≤ε/2:=by
    calc
      _ ≤ ∫ x in Eᶜ, ε/2 ∂ν:=by
        apply integral_mono_ae hIabs.integrableOn (integrable_const _)
        filter_upwards [ae_restrict_mem hE.compl] with x hx
        exact le_of_lt (not_le.mp hx)
      _ = (ε/2)*ν.real Eᶜ:=by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ ε/2:=by
        have hm:ν.real Eᶜ≤1:=by
          change (ν Eᶜ).toReal≤1
          simpa using ENNReal.toReal_mono (measure_ne_top ν univ) (measure_mono (subset_univ Eᶜ))
        nlinarith
  have hi:Integrable (f n) ν:=by
    convert hI.add (integrable_const L) using 1
    funext x; simp
  have hc:(∫ _ : Ω,L ∂ν)=L:=by simp
  rw [Real.dist_eq,←hc,←integral_sub hi (integrable_const L)]
  apply lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x=>f n x-L))
  rw [hsplit]
  linarith
#print axioms bounded_probability_expectation
end FractalFiniteInfoEntropy
