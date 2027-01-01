import FractalHaarPhysical
import Mathlib.Analysis.Matrix.Spectrum

/-! Use Mathlib's Hermitian spectral theorem to remove the supplied
base diagonalization hypothesis. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalSpectral
open FractalHaar FractalHaarPhysical FractalBridge FractalPhysical FractalCesaro FractalProduct
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def specBasis (B:Matrix V V ℂ) (hB:B.IsHermitian) : (Matrix V V ℂ)ˣ :=
  Unitary.toUnits hB.eigenvectorUnitary

theorem spec_decomposition (B:Matrix V V ℂ) (hB:B.IsHermitian) :
    B = (specBasis B hB:Matrix V V ℂ)*Matrix.diagonal
      (fun i => (hB.eigenvalues i:ℂ))*(↑(specBasis B hB)⁻¹:Matrix V V ℂ) := by
  have h := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem ordinary_base_hermitian (G:SimpleGraph V) [DecidableRel G.Adj] :
    ((1:Matrix V V ℂ)+G.adjMatrix ℂ).IsHermitian := by
  change ((1:Matrix V V ℂ)+G.adjMatrix ℂ)ᴴ=(1:Matrix V V ℂ)+G.adjMatrix ℂ
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.add_apply,Complex.star_def,map_add]
  by_cases hij:i=j
  · subst j; simp [SimpleGraph.adjMatrix]
  · have he:G.Adj i j ↔ G.Adj j i := ⟨fun h=>h.symm,fun h=>h.symm⟩
    simp [SimpleGraph.adjMatrix,hij,Ne.symm hij,he]

/-- Exact common Haar probability formula for every Hermitian finite base,
now with its diagonalization produced by Mathlib. -/
theorem all_hermitian_haar (B:Matrix V V ℂ) (hB:B.IsHermitian) 
    (x y:K→V) :
    Tendsto (fun T:ℝ => avg (fun t => (Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj B) t x y):ℂ)) T) atTop
      (𝓝 ((Complex.normSq ((if x=y then 1 else 0) -
          ∏ i,qEntry hB.eigenvalues (specBasis B hB) (x i) (y i)):ℂ) +
      ∫ g,(Complex.normSq (∏ i,localReadout hB.eigenvalues (specBasis B hB)
        g (x i) (y i)):ℂ) ∂μ hB.eigenvalues)) :=
  actual_haar_cesaro B hB.eigenvalues (specBasis B hB) (spec_decomposition B hB) x y

/-- End-to-end exact Haar probability representation of the ordinary graph
strong powers. No assumed base diagonalization or character measure. -/
theorem ordinary_strong_haar (G:SimpleGraph V) [DecidableRel G.Adj] 
    (x y:K→V) :
    let B := (1:Matrix V V ℂ)+G.adjMatrix ℂ
    let hB := ordinary_base_hermitian G
    let U := specBasis B hB
    let lam := hB.eigenvalues
    Tendsto (fun T:ℝ => avg (fun t => (Complex.normSq
      (CyclePilotMatrix.evolution ((strongGraph (K:=K) G).adjMatrix ℂ) t x y):ℂ)) T) atTop
      (𝓝 ((Complex.normSq ((if x=y then 1 else 0) -
        ∏ i,qEntry lam U (x i) (y i)):ℂ) +
      ∫ g,(Complex.normSq (∏ i,localReadout lam U g (x i) (y i)):ℂ) ∂μ lam)) := by
  dsimp only
  rw [strongGraph_adj]
  exact all_hermitian_haar _ (ordinary_base_hermitian G) x y

#print axioms spec_decomposition
#print axioms ordinary_base_hermitian
#print axioms all_hermitian_haar
#print axioms ordinary_strong_haar
end FractalSpectral
