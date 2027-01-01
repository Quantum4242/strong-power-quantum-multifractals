import FractalTimeActualEntropyEndpoint
import FractalArithmeticVisible
import FractalTimeGraphClock

/-! Visible-spectrum repair changes neither the physical observation clock
nor the actual vertex readout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalTimeGrouping
open FractalTimeCLT FractalIIDMoments FractalEntropyFinite FractalHaar FractalEmpirical
open FractalFiniteInfoEntropy FractalProduct FractalArithmetic FractalDensitySpectrum FractalSpectral
variable {d:ℕ}

theorem actual_AC_repair (U:Matrix (Fin d) (Fin d) ℂ) (x:Fin d) (E:Fin d→ℝ)
    (hE:∀ i,Complex.normSq (U x i)≠0→E i≠0)
    (c:ℕ→ℝ) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] :
    actualACWord U x (repairSpectrum E) c s ν=actualACWord U x E c s ν := by
  funext n y
  have he : ∀ i,conj (U x i)≠0→E i≠0 := by
    intro i hi
    apply hE
    intro h
    exact hi (by simp [Complex.normSq_eq_zero.mp h])
  unfold actualACWord
  rw [repair_criticalClock E _ hE]
  have hw (w:Fin n→Fin d) (h:wordAmp (fun k=>conj (U x k)) w≠0) :
      c n*(∏ k,repairSpectrum E (w k))=c n*(∏ k,E (w k)) := by
    rw [repair_word_energy_amp E _ he w h]
  rw [timedDensity_support_congr ν _ _ _ _ hw]

theorem graph_clock_actual_word (B:Matrix (Fin d) (Fin d) ℂ) (hB:B.IsHermitian)
    (x:Fin d) (c:ℕ→ℝ) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (n:ℕ) (y:Fin n→Fin d) :
    (∫ t,Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
      (c n*criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t) y (fun _=>x)) ∂ν)=
      actualACWord (specBasis B hB:Matrix (Fin d) (Fin d) ℂ) x hB.eigenvalues c s ν n y := by
  have h:=congrArg Complex.re (graph_clock_position B hB x n y c s ν hac)
  rw [integral_complex_ofReal,Complex.ofReal_re] at h
  exact h

#print axioms actual_AC_repair
#print axioms graph_clock_actual_word
end FractalTimeGrouping
