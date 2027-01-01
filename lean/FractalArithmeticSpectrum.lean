import FractalArithmeticField
import FractalTimeReturn
noncomputable section
open Finset Classical
open scoped Matrix
namespace FractalArithmetic

theorem rational_matrix_eigenvalues_integral {V:Type*} [Fintype V] [DecidableEq V]
    (A:Matrix V V ℚ) (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hmap:B=A.map (algebraMap ℚ ℂ)) (i:V):
    IsIntegral ℚ (hB.eigenvalues i) := by
  use A.charpoly, Matrix.charpoly_monic A
  have hchar:B.charpoly=A.charpoly.map (algebraMap ℚ ℂ):=by rw [hmap,Matrix.charpoly_map]
  have heval:(B.charpoly).eval (hB.eigenvalues i:ℂ)=0:=by
    rw [hB.charpoly_eq,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (mem_univ i) (by simp)
  apply Complex.ofReal_injective
  change (Complex.ofReal (Polynomial.eval₂ (algebraMap ℚ ℝ) (hB.eigenvalues i) A.charpoly))=0
  have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    (hB.eigenvalues i) A.charpoly
  change Polynomial.eval₂ (algebraMap ℚ ℂ) (hB.eigenvalues i:ℂ) A.charpoly =
    Complex.ofReal (Polynomial.eval₂ (algebraMap ℚ ℝ) (hB.eigenvalues i) A.charpoly) at h
  rw [←h,Polynomial.eval₂_eq_eval_map,←hchar]
  exact heval

#print axioms rational_matrix_eigenvalues_integral
end FractalArithmetic
