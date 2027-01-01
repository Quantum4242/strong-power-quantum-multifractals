import FractalTimeTraceEndpoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalArithmetic FractalSpectral
variable {d:ℕ}

theorem specBasis_isometry (B:Matrix (Fin d) (Fin d) ℂ) (hB:B.IsHermitian):
    let U := (specBasis B hB:Matrix (Fin d) (Fin d) ℂ)
    Uᴴ*U=1 := by
  change (hB.eigenvectorUnitary:Matrix (Fin d) (Fin d) ℂ)ᴴ*
    (hB.eigenvectorUnitary:Matrix (Fin d) (Fin d) ℂ)=1
  exact Unitary.coe_star_mul_self hB.eigenvectorUnitary

theorem rational_ac_word_trace_profile (hd:0<d)
    (A:Matrix (Fin d) (Fin d) ℚ) (B:Matrix (Fin d) (Fin d) ℂ)
    (hB:B.IsHermitian) (hmap:B=A.map (algebraMap ℚ ℂ)) (x:Fin d)
    (hE:∀ i,physicalWeights B hB x i≠0→hB.eigenvalues i≠0)
    (hv:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    Tendsto (physicalWordTraceDistance ν (specBasis B hB:Matrix (Fin d) (Fin d) ℂ)
      x hB.eigenvalues c s) atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  exact realAlg_ac_word_trace_profile hd _ (specBasis_isometry B hB) x _
    (rational_matrix_eigenvalues_integral A B hB hmap)
    (fun i hi=>hE i (fun hz=>hi (Complex.normSq_eq_zero.mp hz)))
    (physicalWeights_sum B hB x) hv c hc s ν hac

#print axioms specBasis_isometry
#print axioms rational_ac_word_trace_profile
end FractalTimeGrouping
