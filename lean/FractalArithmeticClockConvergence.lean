import FractalArithmeticClockApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped Topology
namespace FractalArithmetic

/-- Convergence in probability transfers to every fixed a.c. law.
No boundedness assumption is needed for this part; measurable deviation
events suffice. -/
theorem ac_convergence_in_probability_transfer (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (hac:ν ≪ volume) (H:ℕ→ℝ→ℝ) (L:ℝ→ℝ) (hH:∀ n,Measurable (H n)) (hL:Measurable L)
    (hgood:∀ g,smoothProbDensity g→TendstoInMeasure (densityLaw g) H atTop L):
    TendstoInMeasure ν H atTop L := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let A:=fun n=>{t:ℝ|ε≤‖H n t-L t‖}
  have hA (n:ℕ):MeasurableSet (A n):=measurableSet_le measurable_const ((hH n).sub hL).norm
  apply ac_events_probability_transfer ν hac A hA 0
  intro g hg
  letI:=densityLaw_probability g hg
  exact (tendstoInMeasure_iff_measureReal_norm.mp (hgood g hg)) ε hε

/-- A fixed absolutely continuous law has probability approximants
with both quantitative Fourier inequalities and an arbitrarily small
uniform error in every bounded test observable. -/
theorem ac_quantitative_clock_approx (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (hac:ν ≪ volume) (ε:ℝ) (hε:0<ε):
    ∃ g,smoothProbDensity g ∧
      (∃ C:ℝ,0≤C ∧ (∀ u,‖FractalFiniteInfo.timingChar (densityLaw g) u-1‖≤C*|u|) ∧
        (∀ u,|u| *‖FractalFiniteInfo.timingChar (densityLaw g) u‖≤C)) ∧
      (∀ (h:ℝ→ℝ) (M:ℝ),Measurable h→0≤M→(∀ t,|h t|≤M)→
        |(∫ t,h t ∂ν)-(∫ t,h t ∂densityLaw g)|≤M*ε) := by
  obtain ⟨g,hg,herr⟩:=smoothLaw_approx ν hac ε hε
  refine ⟨g,hg,densityLaw_quantitative g hg,?_⟩
  intro h M hm hM hb
  exact (bounded_law_integral_stability ν hac g hg h hm M hM hb).trans
    (mul_le_mul_of_nonneg_left herr.le hM)

#print axioms ac_convergence_in_probability_transfer
#print axioms ac_quantitative_clock_approx
end FractalArithmetic
