import FractalTimeGraphReadout
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel FractalArithmetic FractalFiniteInfoEntropy FractalSpectral FractalPhysical FractalCesaro
variable {d:ℕ}

theorem graph_clock_position (B:Matrix (Fin d) (Fin d) ℂ) (hB:B.IsHermitian)
    (x:Fin d) (n:ℕ) (y:Fin n→Fin d) (c:ℕ→ℝ) (s:ℝ)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    (∫ t, (Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
      (c n*criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t) y (fun _=>x)):ℂ) ∂ν)=
      (tensor (K:=Fin n) (specBasis B hB:Matrix (Fin d) (Fin d) ℂ) *
      timedDensity ν (fun w:Fin n→Fin d=>c n*(∏ k,hB.eigenvalues (w k))) (wordAmp (fun k=>conj ((specBasis B hB:Matrix (Fin d) (Fin d) ℂ) x k)))
       (criticalClock (physicalWeights B hB x) hB.eigenvalues c s n) *
       (tensor (K:=Fin n) (specBasis B hB:Matrix (Fin d) (Fin d) ℂ))ᴴ) y y := by
  let U:Matrix (Fin d) (Fin d) ℂ:=specBasis B hB
  let T:=criticalClock (physicalWeights B hB x) hB.eigenvalues c s n
  let g:ℝ→ℝ:=fun t=>(ν.rnDeriv volume t).toReal
  have hg:Integrable g:=rnDensity_integrable ν hac
  have he:(∫ t,(Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
      (c n*T*t) y (fun _=>x)):ℂ) ∂ν)=
      ∫ t,(g t:ℂ)*(Complex.normSq (maskedWave (wordGroup U x hB.eigenvalues n)
        (fun l=>T*(c n*l.val)) (fun _=>True) t y):ℂ) := by
    rw [←integral_rnDeriv_smul hac]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [graph_phase_readout B hB x n y (c n) T t]
    rfl
  rw [he,weighted_masked_exact _ _ _ T g hg y]
  have hh: weightedMaskedKernel (fun l:↥(energyLabels hB.eigenvalues n)=>c n*l.val) (fun _=>True) T g
    =kernel (fun l=>c n*l.val) (fun z=>weightedKernel g (T*z)) := by
    ext i j
    simp [weightedMaskedKernel,kernel]
  rw [hh]
  change criticalGroupedWindow U x hB.eigenvalues c s g n y=_
  rw [groupedWindow_as_density,weightedDensity_rnDensity ν hac]
  rfl

#print axioms graph_clock_position
end FractalTimeGrouping
