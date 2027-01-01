import CyclePilotMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Actual arbitrary finite strong-product matrix exponential from the
frozen QWM-09 physical spectral readout (CyclePilotMatrix). -/
noncomputable section
open Finset Classical
open scoped BigOperators Matrix
namespace FractalProduct
variable {K V : Type*} [Fintype K] [Fintype V] [DecidableEq V]

def tensor (A : Matrix V V ℂ) : Matrix (K → V) (K → V) ℂ :=
  fun x y => ∏ i, A (x i) (y i)

theorem tensor_mul (A B : Matrix V V ℂ) :
    tensor (K:=K) (A * B) = tensor A * tensor B := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [tensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i v => A (x i) v * B v (y i))

theorem tensor_one : tensor (K:=K) (1 : Matrix V V ℂ) = 1 := by
  ext x y
  classical
  by_cases h : x = y
  · subst y
    simp [tensor, Matrix.one_apply]
  · have hn : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := hn
    unfold tensor
    rw [Matrix.one_apply, if_neg h]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [Matrix.one_apply,hi])

def tensorUnits (U : (Matrix V V ℂ)ˣ) : (Matrix (K→V) (K→V) ℂ)ˣ :=
  ⟨tensor ↑U, tensor ↑U⁻¹, by rw [←tensor_mul, Units.mul_inv, tensor_one],
    by rw [←tensor_mul, Units.inv_mul, tensor_one]⟩

theorem tensor_diagonal (a : V → ℂ) :
    tensor (K:=K) (Matrix.diagonal a) = Matrix.diagonal (fun x => ∏ i, a (x i)) := by
  ext x y
  classical
  by_cases h : x = y
  · subst y
    simp [tensor, Matrix.diagonal_apply]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    rw [Matrix.diagonal_apply, if_neg h]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [Matrix.diagonal_apply,hi])

theorem tensor_diagonalized (B : Matrix V V ℂ) (U : (Matrix V V ℂ)ˣ) (lam : V→ℂ)
    (hB : B = (U : Matrix V V ℂ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix V V ℂ)) :
    tensor (K:=K) B = (↑(tensorUnits (K:=K) U) : Matrix (K→V) (K→V) ℂ) *
      Matrix.diagonal (fun x => ∏ i, lam (x i)) * (↑(tensorUnits (K:=K) U)⁻¹ : Matrix (K→V) (K→V) ℂ) := by
  rw [hB, tensor_mul, tensor_mul, tensor_diagonal]
  rfl

/-- The unshifted product evolution (the scalar shift of the physical
strong-product adjacency is treated separately below). -/
theorem tensor_evolution (B : Matrix V V ℂ) (U : (Matrix V V ℂ)ˣ) (lam : V→ℂ)
    (hB : B = (U : Matrix V V ℂ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix V V ℂ))
    (t:ℝ) (x y:K→V) :
    CyclePilotMatrix.evolution (tensor B) t x y =
    ∑ a : K→V, (∏ i,(U : Matrix V V ℂ) (x i) (a i)) *
      Complex.exp (Complex.I * (t:ℂ) * ∏ i, lam (a i)) *
      (∏ i,(↑U⁻¹ : Matrix V V ℂ) (a i) (y i)) := by
  rw [CyclePilotMatrix.evolution_entry _ (tensorUnits (K:=K) U) _ (tensor_diagonalized B U lam hB)]
  rfl

/-- Ordinary strong product adjacency in a product vertex basis:
every coordinate stays or traverses an ordinary edge, and at least one traverses. -/
def strongAdj (B : Matrix V V ℂ) : Matrix (K→V) (K→V) ℂ :=
  tensor B - 1

theorem strong_diagonalized (B : Matrix V V ℂ) (U : (Matrix V V ℂ)ˣ) (lam : V→ℂ)
    (hB : B = (U : Matrix V V ℂ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix V V ℂ)) :
    strongAdj (K:=K) B = (↑(tensorUnits (K:=K) U) : Matrix (K→V) (K→V) ℂ) *
      Matrix.diagonal (fun x => (∏ i, lam (x i)) - 1) * (↑(tensorUnits (K:=K) U)⁻¹ : Matrix (K→V) (K→V) ℂ) := by
  unfold strongAdj
  rw [tensor_diagonalized B U lam hB]
  have hd : Matrix.diagonal (fun x : K→V => (∏ i, lam (x i)) - 1) =
      Matrix.diagonal (fun x : K→V => ∏ i, lam (x i)) - 1 := by
    ext i j
    by_cases h : i=j
    · subst j; simp [Matrix.diagonal_apply,Matrix.one_apply]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [hd, mul_sub, sub_mul, mul_one, Units.mul_inv]

theorem actual_strong_evolution (B : Matrix V V ℂ) (U : (Matrix V V ℂ)ˣ) (lam : V→ℂ)
    (hB : B = (U : Matrix V V ℂ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix V V ℂ))
    (t:ℝ) (x y:K→V) :
    CyclePilotMatrix.evolution (strongAdj B) t x y =
    ∑ a : K→V, (∏ i,(U : Matrix V V ℂ) (x i) (a i)) *
      Complex.exp (Complex.I * (t:ℂ) * ((∏ i, lam (a i))-1)) *
      (∏ i,(↑U⁻¹ : Matrix V V ℂ) (a i) (y i)) := by
  rw [CyclePilotMatrix.evolution_entry _ (tensorUnits (K:=K) U) _ (strong_diagonalized B U lam hB)]
  rfl

#print axioms tensor_mul
#print axioms tensor_one
#print axioms tensor_diagonal
#print axioms tensor_diagonalized
#print axioms tensor_evolution
#print axioms strong_diagonalized
#print axioms actual_strong_evolution
end FractalProduct
