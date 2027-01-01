import FractalTimeFullPrefix
import FractalTimeInvisibleEndpoint
import FractalTimeGraphFinal

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalIIDMoments FractalHaar FractalEmpirical FractalArithmetic FractalSpectral
variable {d:ℕ}

theorem visible_AC_prefix_limit (hd:0<d) (U:Matrix (Fin d) (Fin d) ℂ) (hU:Uᴴ*U=1)
    (x:Fin d) (E:Fin d→ℝ) (hAlg:∀ i,IsIntegral ℚ (E i)) (hE:∀ i,U x i≠0→E i≠0)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (m:ℕ) (a:Fin m→Fin d):
    Tendsto (prefixReadout (actualACWord U x E c s ν) m a) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*prob (initialFrequency x) a+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*dephasedPosition U x E m a)) := by
  have he:∀ i,Complex.normSq (U x i)≠0→E i≠0:=fun i hi=>hE i (fun hz=>hi (by simp [hz]))
  have h := actual_AC_prefix_limit hd U hU x (repairSpectrum E) (repairSpectrum_integral E hAlg)
    (repairSpectrum_ne_zero E) hu (by rw [repair_log_variance E _ he]; exact hv) c hc s ν hac m a
  rw [actual_AC_repair U x E he c s ν,←dephased_visible_congr U x E (repairSpectrum E)
      (fun i hi=>by simp [repairSpectrum,hE i hi]) m a] at h
  exact h

theorem rational_graph_AC_prefix_limit (hd:0<d) (A:Matrix (Fin d) (Fin d) ℚ) (B:Matrix (Fin d) (Fin d) ℂ)
    (hB:B.IsHermitian) (hmap:B=A.map (algebraMap ℚ ℂ)) (x:Fin d)
    (hE:∀ i,physicalWeights B hB x i≠0→hB.eigenvalues i≠0)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (m:ℕ) (a:Fin m→Fin d):
    Tendsto (prefixReadout (actualGraphLaw B hB x c s ν) m a) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal*prob (initialFrequency x) a+
        (1-(gaussianReal 0 1 (Set.Iic (-s))).toReal)*dephasedPosition (specBasis B hB:Matrix (Fin d) (Fin d) ℂ) x hB.eigenvalues m a)) := by
  rw [actualGraphLaw_eq B hB x c s ν hac]
  exact visible_AC_prefix_limit hd _ (specBasis_isometry B hB) x _
    (rational_matrix_eigenvalues_integral A B hB hmap)
    (fun i hi=>hE i (fun hz=>hi (Complex.normSq_eq_zero.mp hz))) (physicalWeights_sum B hB x) hv c hc s ν hac m a

#print axioms visible_AC_prefix_limit
#print axioms rational_graph_AC_prefix_limit
end FractalTimeGrouping
