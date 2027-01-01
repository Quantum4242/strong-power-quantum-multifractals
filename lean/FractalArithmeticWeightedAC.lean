import FractalArithmeticWeightedPhysical
import FractalFiniteInfoEntropyTimingDensity
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate Matrix
namespace FractalArithmetic
open FractalTimeGrouping FractalFiniteInfo FractalFiniteInfoEntropy FractalCesaro FractalWindowKernel FractalTimeCLT FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
variable {d:ℕ}

theorem rnDensity_integrable (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Integrable (fun t=>(ν.rnDeriv volume t).toReal) := by
  have h := (integrable_toReal_rnDeriv_mul_iff (f:=fun _:ℝ=>(1:ℝ)) hac).mpr (integrable_const 1)
  simpa using h

theorem weightedKernel_rnDensity (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) (u:ℝ):
    weightedKernel (fun t=>(ν.rnDeriv volume t).toReal) u=timingChar ν u := by
  unfold weightedKernel timingChar
  rw [←integral_rnDeriv_smul hac]
  rfl

theorem weightedDensity_rnDensity {S:Type*} [Fintype S] [DecidableEq S]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) (E:S→ℝ) (a:S→ℂ) (T:ℝ):
    weightedDensity E a T (fun t=>(ν.rnDeriv volume t).toReal)=timedDensity ν E a T := by
  ext i j
  rw [timedDensity_entry,weightedDensity,weightedKernel_rnDensity ν hac]

theorem weightedHybridDensity_rnDensity {S:Type*} [Fintype S] [DecidableEq S]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) (E:S→ℝ) (a:S→ℂ)
    (P Q:S→Prop) [DecidablePred P] [DecidablePred Q]:
    weightedHybridDensity E a P Q (fun t=>(ν.rnDeriv volume t).toReal)=hybridDensity E a P Q := by
  rw [weightedHybridDensity,weightedKernel_rnDensity ν hac]
  have hh:timingChar ν 0=1 := by simp [timingChar,phase]
  rw [hh,one_smul]

/-- End-to-end T5 readout: an arbitrary fixed absolutely continuous
probability law produces the same asymptotic slow/fast hybrid readout,
with no quantitative decay or moment assumptions on that law. -/
theorem realAlg_ac_physical_limit (hd:0<d) (e:Fin d→ℝ) (he:∀ i,IsIntegral ℚ (e i)) (hE:∀ i,e i≠0)
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |e j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (hU:∀ n,(U n)ᴴ*U n=1)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    let p := fun i=>Complex.normSq (b i)
    let T := criticalClock p e c s
    let r := fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
    Tendsto (fun n=>∑ x,‖(U n*timedDensity ν (fun w:Fin n→Fin d=>c n*(∏ i,e (w i))) (wordAmp b) (T n)*(U n)ᴴ) x x-
      (U n*hybridDensity (fun w:Fin n→Fin d=>c n*(∏ i,e (w i))) (wordAmp b)
        (fun w=>T n*|c n*(∏ i,e (w i))|≤Real.exp (-r n))
        (fun w=>Real.exp (r n)≤T n*|c n*(∏ i,e (w i))|)*(U n)ᴴ) x x‖) atTop (𝓝 0) := by
  have h := realAlg_weighted_physical_limit hd e he hE b hb hvar c hc s U hU
    (fun t=>(ν.rnDeriv volume t).toReal) (rnDensity_integrable ν hac)
  simpa only [weightedDensity_rnDensity ν hac,weightedHybridDensity_rnDensity ν hac] using h

#print axioms rnDensity_integrable
#print axioms weightedKernel_rnDensity
#print axioms realAlg_ac_physical_limit
end FractalArithmetic
