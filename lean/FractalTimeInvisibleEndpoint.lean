import FractalTimeInvisiblePrior
import FractalTimeInvisibleReadout

/-! Actual physical T5 position information endpoints: zero levels of
zero initial mass are not excluded by the nonzero visible-spectrum condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalTimeGrouping
open FractalTimeCLT FractalIIDMoments FractalEntropyFinite FractalHaar FractalEmpirical
open FractalFiniteInfoEntropy FractalProduct FractalArithmetic FractalDensitySpectrum FractalSpectral
variable {d:ℕ}

theorem visible_AC_shannon_rate (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (fun n=>entropy (actualACWord U x E c s ν n)/(n:ℝ)) atTop
      (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,entropy (phaseProb U x E g) ∂μ E)) := by
  have he:∀ i,Complex.normSq (U x i)≠0→E i≠0:=fun i hi=>hE i (fun hz=>hi (by simp [hz]))
  have h := actual_AC_shannon_rate hd U hU x (repairSpectrum E) (repairSpectrum_integral E hAlg)
    (repairSpectrum_ne_zero E) hu (by rw [repair_log_variance E _ he]; exact hv) c hc s ν hac
  rw [actual_AC_repair U x E he c s ν] at h
  have hp := visible_prior_continuous_congr U x E (repairSpectrum E) hE
    (fun i hi=>by simp [repairSpectrum,hE i hi]) hU hu entropy (by unfold entropy; fun_prop)
  rw [←hp] at h
  exact h

theorem visible_AC_empirical_weak_limit (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (F:((Fin d)→ℝ)→ℝ) (hF:Continuous F):
    Tendsto (empiricalTest (actualACWord U x E c s ν) F) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*F (initialFrequency x)+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*∫ g,F (phaseProb U x E g) ∂μ E)) := by
  have he:∀ i,Complex.normSq (U x i)≠0→E i≠0:=fun i hi=>hE i (fun hz=>hi (by simp [hz]))
  have h := actual_AC_empirical_weak_limit hd U hU x (repairSpectrum E) (repairSpectrum_integral E hAlg)
    (repairSpectrum_ne_zero E) hu (by rw [repair_log_variance E _ he]; exact hv) c hc s ν hac F hF
  rw [actual_AC_repair U x E he c s ν] at h
  have hp := visible_prior_continuous_congr U x E (repairSpectrum E) hE
    (fun i hi=>by simp [repairSpectrum,hE i hi]) hU hu F hF
  rw [←hp] at h
  exact h

theorem rational_graph_AC_shannon_rate (hd:0<d) (A:Matrix (Fin d) (Fin d) ℚ) (B:Matrix (Fin d) (Fin d) ℂ)
    (hB:B.IsHermitian) (hmap:B=A.map (algebraMap ℚ ℂ)) (x:Fin d)
    (hE:∀ i,physicalWeights B hB x i≠0→hB.eigenvalues i≠0)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (fun n=>entropy (fun y:Fin n→Fin d=>∫ t,Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
        (c n*criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t) y (fun _=>x)) ∂ν)/(n:ℝ))
      atTop (𝓝 ((1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*
        ∫ g,entropy (phaseProb (specBasis B hB:Matrix (Fin d) (Fin d) ℂ) x hB.eigenvalues g) ∂μ hB.eigenvalues)) := by
  simp_rw [graph_clock_actual_word B hB x c s ν hac]
  exact visible_AC_shannon_rate hd _ (specBasis_isometry B hB) x _ (rational_matrix_eigenvalues_integral A B hB hmap)
    (fun i hi=>hE i (fun hz=>hi (Complex.normSq_eq_zero.mp hz))) (physicalWeights_sum B hB x) hv c hc s ν hac

theorem rational_graph_AC_empirical_limit (hd:0<d) (A:Matrix (Fin d) (Fin d) ℚ) (B:Matrix (Fin d) (Fin d) ℂ)
    (hB:B.IsHermitian) (hmap:B=A.map (algebraMap ℚ ℂ)) (x:Fin d)
    (hE:∀ i,physicalWeights B hB x i≠0→hB.eigenvalues i≠0)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (F:((Fin d)→ℝ)→ℝ) (hF:Continuous F):
    Tendsto (empiricalTest (fun n y=>∫ t,Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B)
        (c n*criticalClock (physicalWeights B hB x) hB.eigenvalues c s n*t) y (fun _=>x)) ∂ν) F)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*F (initialFrequency x)+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*
        ∫ g,F (phaseProb (specBasis B hB:Matrix (Fin d) (Fin d) ℂ) x hB.eigenvalues g) ∂μ hB.eigenvalues)) := by
  simp_rw [graph_clock_actual_word B hB x c s ν hac]
  exact visible_AC_empirical_weak_limit hd _ (specBasis_isometry B hB) x _
    (rational_matrix_eigenvalues_integral A B hB hmap)
    (fun i hi=>hE i (fun hz=>hi (Complex.normSq_eq_zero.mp hz))) (physicalWeights_sum B hB x) hv c hc s ν hac F hF

#print axioms visible_AC_shannon_rate
#print axioms visible_AC_empirical_weak_limit
#print axioms rational_graph_AC_shannon_rate
#print axioms rational_graph_AC_empirical_limit
end FractalTimeGrouping
