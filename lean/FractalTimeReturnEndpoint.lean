import FractalTimeSpatialEndpoint
import FractalTimeACReturn
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel FractalArithmetic FractalFiniteInfoEntropy FractalSpectral
variable {d:ℕ}

theorem realAlg_ac_word_return (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ)
    (hU:Uᴴ*U=1) (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (fun n => ((tensor (K:=Fin n) U * timedDensity ν (fun w:Fin n→Fin d=>c n*(∏ k,E (w k)))
       (wordAmp (fun k=>conj (U x k))) (criticalClock (fun k=>Complex.normSq (U x k)) E c s n)
       *(tensor (K:=Fin n) U)ᴴ) (fun _=>x) (fun _=>x)).re)
      atTop (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal)^2)) := by
  let g:ℝ→ℝ:=fun t=>(ν.rnDeriv volume t).toReal
  have hg1 : ∫ t,g t=1:=by
    simpa [g] using (integral_toReal_rnDeriv_mul (f:=fun _ : ℝ => (1:ℝ)) hac)
  have herr:=critical_grouped_error_ac_algebraic hd U hU x E hAlg hE hu hv c hc s ν hac
  have ht:=critical_grouped_window_return U x E c s hu hv hc hE g hg1 herr
  apply ht.congr
  intro n
  rw [groupedWindow_as_density,weightedDensity_rnDensity ν hac]

#print axioms realAlg_ac_word_return
end FractalTimeGrouping
