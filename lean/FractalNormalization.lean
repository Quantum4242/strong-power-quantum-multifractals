import FractalSpectral
import Mathlib.Analysis.Matrix.Normed

/-! The local Haar readouts are actual substochastic probability rows,
whose mass is the nonzero spectral projector, independent of phase. -/
noncomputable section
open Finset Classical
open scoped BigOperators Matrix ComplexConjugate
namespace FractalNormalization
open FractalHaar FractalHaarPhysical FractalBridge
variable {V:Type*} [Fintype V] [DecidableEq V]

def phaseVec (lam:V→ℝ) (g:space lam) (a:V) : ℂ :=
    if lam a≠0 then (g.2.1 a:ℂ) else 0

def localMatrix (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) : Matrix V V ℂ :=
  (U:Matrix V V ℂ)*Matrix.diagonal (phaseVec lam g)*(↑U⁻¹:Matrix V V ℂ)

def nonzeroMatrix (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) : Matrix V V ℂ :=
  (U:Matrix V V ℂ)*Matrix.diagonal (fun a=>if lam a≠0 then 1 else 0)*(↑U⁻¹:Matrix V V ℂ)

theorem localMatrix_entry (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) (x y:V) :
    localMatrix lam U g x y=localReadout lam U g x y := by
  unfold localMatrix localReadout
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro a ha
  unfold phaseVec baseCoeff
  by_cases h:lam a=0 <;> simp [h] <;> ring

theorem nonzeroMatrix_entry (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (x y:V) :
    nonzeroMatrix lam U x y=qEntry lam U x y := by
  unfold nonzeroMatrix qEntry baseCoeff
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h:lam a=0 <;> simp [h]

theorem phase_diagonal_square (lam:V→ℝ) (g:space lam) :
    Matrix.diagonal (phaseVec lam g) * star (Matrix.diagonal (phaseVec lam g)) =
       Matrix.diagonal (fun a:V=>if lam a≠0 then 1 else 0) := by
  have hD : star (Matrix.diagonal (phaseVec lam g)) =
      Matrix.diagonal (fun a=>conj (phaseVec lam g a)) := by
    ext i j
    by_cases h:i=j
    · subst j; simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.star_def]
    · simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.star_def,
          Matrix.diagonal_apply,h,Ne.symm h]
  rw [hD,Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases h:lam a=0
  · simp [phaseVec,h]
  · simp only [phaseVec,if_pos h,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]

theorem localMatrix_square (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam)
    (hU : star (U:Matrix V V ℂ)=(↑U⁻¹:Matrix V V ℂ))
    (hUi : star (↑U⁻¹:Matrix V V ℂ)=(U:Matrix V V ℂ)) :
    localMatrix lam U g*star (localMatrix lam U g)=nonzeroMatrix lam U := by
  unfold localMatrix nonzeroMatrix
  rw [star_mul,star_mul,hU,hUi]
  let D := Matrix.diagonal (phaseVec lam g)
  change (U:Matrix V V ℂ)*D*(↑U⁻¹:Matrix V V ℂ)*
      ((U:Matrix V V ℂ)*(star D*(↑U⁻¹:Matrix V V ℂ))) = _
  calc
    _ = (U:Matrix V V ℂ)*D*((↑U⁻¹:Matrix V V ℂ)*(U:Matrix V V ℂ))*
      star D*(↑U⁻¹:Matrix V V ℂ) := by simp only [mul_assoc]
    _ = (U:Matrix V V ℂ)*(D*star D)*(↑U⁻¹:Matrix V V ℂ) := by
      rw [Units.inv_mul,mul_one,mul_assoc (↑U:Matrix V V ℂ)]
    _ = _ := by rw [phase_diagonal_square]

theorem local_row_mass (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam)
    (hU : star (U:Matrix V V ℂ)=(↑U⁻¹:Matrix V V ℂ))
    (hUi : star (↑U⁻¹:Matrix V V ℂ)=(U:Matrix V V ℂ)) (x:V) :
    (∑ y, (Complex.normSq (localReadout lam U g x y):ℂ))=qEntry lam U x x := by
  have he := congrArg (fun M:Matrix V V ℂ=>M x x) (localMatrix_square lam U g hU hUi)
  rw [Matrix.mul_apply,nonzeroMatrix_entry] at he
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,localMatrix_entry] at he
  exact he

theorem canonical_row_mass (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (g:space hB.eigenvalues) (x:V) :
    (∑ y, (Complex.normSq (localReadout hB.eigenvalues
      (FractalSpectral.specBasis B hB) g x y):ℂ))=
      qEntry hB.eigenvalues (FractalSpectral.specBasis B hB) x x := by
  apply local_row_mass
  · rfl
  · exact star_star _

#print axioms localMatrix_entry
#print axioms nonzeroMatrix_entry
#print axioms phase_diagonal_square
#print axioms localMatrix_square
#print axioms local_row_mass
#print axioms canonical_row_mass
end FractalNormalization
