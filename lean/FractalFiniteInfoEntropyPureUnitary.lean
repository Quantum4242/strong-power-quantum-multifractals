import FractalFiniteInfoRenyiStrongWord
import FractalFiniteInfoEntropyLocalUnitary

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix Kronecker ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalDensityMarginals FractalEntropyFinite FractalPairEntropy FractalPurity
set_option backward.isDefEq.respectTransparency false
variable {S R:Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

/-- Schmidt-order entanglement of an arbitrary bipartite coefficient
matrix, using the characteristic roots of the actual reduced state. -/
def matrixPureOrder (M:Matrix S R ℂ) (q:ℝ):ℝ :=
  if q=1 then rootEntropy (M*Mᴴ).charpoly else Real.log (rootMoment (M*Mᴴ).charpoly q)/(1-q)

lemma matrixPureOrder_eq [Nonempty S] [Nonempty R] (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t q:ℝ):
    matrixPureOrder (coeffMat E F a b t) q=pureOrder E F a b t q:=by
  unfold matrixPureOrder pureOrder
  split_ifs
  · exact rootEntropy_charpoly _ (reduced_hermitian E F a b t)
  · unfold pureRenyi renyi
    exact congrArg (fun x:ℝ=>Real.log x/(1-q)) (rootMoment_charpoly _ (reduced_hermitian E F a b t) q)

lemma transposeUnitary_mem (V:unitary (Matrix R R ℂ)):
    (V:Matrix R R ℂ)ᵀ∈unitary (Matrix R R ℂ):=by
  rw [Unitary.mem_iff]
  constructor
  · have H:=congrArg Matrix.transpose (Unitary.coe_mul_star_self V)
    simpa [Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.transpose_mul,
      Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose] using H
  · have H:=congrArg Matrix.transpose (Unitary.coe_star_mul_self V)
    simpa [Matrix.star_eq_conjTranspose,Matrix.transpose_mul,
      Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose] using H

def transposeUnitary (V:unitary (Matrix R R ℂ)):unitary (Matrix R R ℂ) :=
    ⟨(V:Matrix R R ℂ)ᵀ,transposeUnitary_mem V⟩

lemma matrixPureOrder_unitary (M:Matrix S R ℂ) (U:unitary (Matrix S S ℂ)) (V:unitary (Matrix R R ℂ)) (q:ℝ):
    matrixPureOrder ((U:Matrix S S ℂ)*M*(V:Matrix R R ℂ)) q=matrixPureOrder M q:=by
  have H:((U:Matrix S S ℂ)*M*(V:Matrix R R ℂ))*((U:Matrix S S ℂ)*M*(V:Matrix R R ℂ))ᴴ =
      conjugate (star U) (M*Mᴴ):=by
    rw [conjugate,Unitary.conjStarAlgAut_star_apply]
    simp only [Matrix.conjTranspose_mul,Unitary.coe_star,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (V:Matrix R R ℂ) (V:Matrix R R ℂ)ᴴ,
      ←Matrix.star_eq_conjTranspose,←Unitary.coe_star,Unitary.coe_mul_star_self,Matrix.one_mul]
  unfold matrixPureOrder
  rw [H,conjugate_charpoly]

/-- The right local ket transformation acts by transpose on the
coefficient matrix. All positive Rényi orders and von Neumann entropy
are invariant under the true local action. -/
theorem pureOrder_localUnitary [Nonempty S] [Nonempty R]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t q:ℝ)
    (U:unitary (Matrix S S ℂ)) (V:unitary (Matrix R R ℂ)):
    matrixPureOrder ((U:Matrix S S ℂ)*coeffMat E F a b t*(V:Matrix R R ℂ)ᵀ) q=
      pureOrder E F a b t q:=by
  exact (matrixPureOrder_unitary _ U (transposeUnitary V) q).trans (matrixPureOrder_eq E F a b t q)

#print axioms matrixPureOrder_unitary
#print axioms pureOrder_localUnitary
end FractalFiniteInfoEntropy
