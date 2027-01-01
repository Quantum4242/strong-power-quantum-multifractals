import FractalFiniteInfoEntropyQMINormalization

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments FractalTimeCLT FractalSpectral
set_option backward.isDefEq.respectTransparency false
variable {k:ℕ}

/-- Local spectral coordinates of a vertex-localized walk, using the
actual unitary eigenbasis. The graph application chooses B=I+A. -/
def vertexSpectralAmp (B:Matrix (Fin k) (Fin k) ℂ) (hB:B.IsHermitian) (x:Fin k) (i:Fin k):ℂ :=
  conj ((specBasis B hB:Matrix (Fin k) (Fin k) ℂ) x i)

lemma vertexSpectralAmp_law (B:Matrix (Fin k) (Fin k) ℂ) (hB:B.IsHermitian) (x:Fin k):
    law (vertexSpectralAmp B hB x)=physicalWeights B hB x:=by
  funext i
  simp [vertexSpectralAmp,law,physicalWeights]

/-- Actual vertex initial amplitudes and eigenvalues of a rational
Hermitian base matrix. For simple graph strong powers the base is I+A,
as in strongGraph_adj; the identity energy shift cancels from density
entries. This theorem expresses the QMI in local spectral coordinates. -/
theorem rational_vertex_criticalQMI (hk:0<k) (D:Matrix (Fin k) (Fin k) ℚ)
    (B:Matrix (Fin k) (Fin k) ℂ) (hB:B.IsHermitian)
    (hmap:B=D.map (algebraMap ℚ ℂ)) (x:Fin k)
    (hE:∀ i,vertexSpectralAmp B hB x i≠0→hB.eigenvalues i≠0)
    (hvar:0<variance (physicalWeights B hB x) (fun j=>Real.log |hB.eigenvalues j|))
    (A C:ℕ→ℕ) (η:ℝ) (hη:0<η) (hη1:η<1) (hAC:∀ n,A n+C n=n)
    (hAr:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η)):
    ∃ (r:ℕ) (v:Fin k→Label r) (L:(Fin r→ℤ)→ₗ[ℤ]ℝ) (j:Fin k),
      0<physicalWeights B hB x j ∧ v j=0 ∧ Function.Injective (decode L) ∧
      Full (physicalWeights B hB x) v ∧
      (∀ i,physicalWeights B hB x i≠0 → hB.eigenvalues i=hB.eigenvalues j*decode L (Multiplicative.ofAdd (v i))) ∧
      ∀ (ν:ProbabilityMeasure ℝ), (ν:Measure ℝ) ≪ volume → ∀ (s:ℝ) (c:ℕ→ℝ), (∀ n,0<c n) →
      Tendsto (fun n:ℕ=>observedQMI (ν:Measure ℝ) (fun u:Fin (A n)→Fin k=>c n*energy hB.eigenvalues u)
        (energy (K:=Fin (C n)) hB.eigenvalues) (wordAmp (vertexSpectralAmp B hB x))
        (wordAmp (vertexSpectralAmp B hB x))
        (criticalClock (physicalWeights B hB x) hB.eigenvalues c s n)/Real.log n) atTop
        (𝓝 ((r:ℝ)/2*((stdGauss:Measure ℝ).real (Ioi (-s))))) := by
  have hb:∑ i,Complex.normSq (vertexSpectralAmp B hB x i)=1:=by
    change ∑ i,law (vertexSpectralAmp B hB x) i=1
    rw [vertexSpectralAmp_law,physicalWeights_sum]
  have H:=visible_realAlg_ac_normalizedQMI hk hB.eigenvalues
    (rational_matrix_eigenvalues_integral D B hB hmap) (vertexSpectralAmp B hB x) hb hE
    (by rw [vertexSpectralAmp_law];exact hvar) A C η hη hη1 hAC hAr
  rw [vertexSpectralAmp_law] at H
  exact H

#print axioms rational_vertex_criticalQMI
end FractalFiniteInfoEntropy
