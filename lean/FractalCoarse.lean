import CyclePilotMatrix
import Mathlib.Analysis.Matrix.Normed

/-! Arbitrary commuting Hermitian couplings preserve actual cell readout
probability at every real time, at every initial vertex. -/
noncomputable section
open Finset Classical
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Operator
namespace FractalCoarse
variable {V:Type*} [Fintype V] [DecidableEq V]

def evolution (A:Matrix V V ℂ) (t:ℝ) := CyclePilotMatrix.evolution A t

def cell (C:Finset V) : Matrix V V ℂ :=
  Matrix.diagonal (fun j=>if j∈C then 1 else 0)

theorem evolution_unitary (A:Matrix V V ℂ) (hA:star A=A) (t:ℝ) :
    evolution A t * star (evolution A t)=1 := by
  let B : Matrix V V ℂ := (Complex.I*(t:ℂ)) • A
  change NormedSpace.exp B * star (NormedSpace.exp B)=1
  have hskew : star B = -B := by
    unfold B
    rw [star_smul,hA]
    simp [Complex.conj_I,Complex.conj_ofReal,neg_smul]
  have hstar : star (NormedSpace.exp B) = NormedSpace.exp (-B) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      ← Matrix.star_eq_conjTranspose,hskew]
  rw [hstar, ← Matrix.exp_add_of_commute B (-B) (Commute.refl B).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]

theorem commutes_cell_of_block (K:Matrix V V ℂ) (C:Finset V)
    (h:∀ i j,(i∈C ↔ j∈C) ∨ K i j=0) : Commute K (cell C) := by
  show K*cell C = cell C*K
  ext i j
  simp only [cell,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rcases h i j with he|hz
  · by_cases hi:i∈C
    · have hj := he.mp hi
      simp [hi,hj]
    · have hj : j∉C := fun hj => hi (he.mpr hj)
      simp [hi,hj] 
  · simp [hz]

theorem evolution_add (A K:Matrix V V ℂ) (h:Commute A K) (t:ℝ) :
    evolution (A+K) t=evolution A t*evolution K t := by
  unfold evolution CyclePilotMatrix.evolution
  rw [smul_add,Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)]

theorem cell_entry (U:Matrix V V ℂ) (C:Finset V) (x:V) :
    (U*cell C*star U) x x = ∑ j∈C,(Complex.normSq (U x j):ℂ) := by
  classical
  rw [Matrix.mul_apply]
  simp only [cell,Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Complex.star_def]
  have hsum : (∑ j:V, (U x j * (if j∈C then 1 else 0))*conj (U x j)) =
      ∑ j:V, if j∈C then (Complex.normSq (U x j):ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:j∈C <;> simp [h,Complex.mul_conj]
  rw [hsum,←Finset.sum_filter]
  simp

theorem coarse_invariance (A K:Matrix V V ℂ) (C:Finset V)
    (hK:star K=K) (hc:Commute A K) (hcell:Commute K (cell C))
    (t:ℝ) (x:V) :
    (∑ j∈C,Complex.normSq (evolution (A+K) t x j)) =
      ∑ j∈C,Complex.normSq (evolution A t x j) := by
  have hcomm : Commute (evolution K t) (cell C) := by
    unfold evolution CyclePilotMatrix.evolution
    exact ((hcell.smul_left (Complex.I*(t:ℂ))).symm.exp_right).symm
  have hunit := evolution_unitary K hK t
  have he : evolution (A+K) t * cell C * star (evolution (A+K) t) =
      evolution A t * cell C * star (evolution A t) := by
    rw [evolution_add A K hc,star_mul]
    calc
      _ = evolution A t * (evolution K t * cell C) * star (evolution K t) *
          star (evolution A t) := by simp only [mul_assoc]
      _ = evolution A t * (cell C * evolution K t) * star (evolution K t) *
          star (evolution A t) := by rw [hcomm.eq]
      _ = evolution A t * cell C * star (evolution A t) := by
        simp only [mul_assoc]
        rw [←mul_assoc (evolution K t),hunit,one_mul]
  have hh := congrArg (fun M:Matrix V V ℂ=>M x x) he
  rw [cell_entry,cell_entry] at hh
  exact_mod_cast hh

theorem actual_block_coarse (A K:Matrix V V ℂ) (C:Finset V)
    (hK:star K=K) (hc:Commute A K)
    (hblock:∀ i j,(i∈C ↔ j∈C) ∨ K i j=0) (t:ℝ) (x:V) :
    (∑ j∈C,Complex.normSq (evolution (A+K) t x j)) =
      ∑ j∈C,Complex.normSq (evolution A t x j) :=
  coarse_invariance A K C hK hc (commutes_cell_of_block K C hblock) t x

#print axioms evolution_unitary
#print axioms commutes_cell_of_block
#print axioms evolution_add
#print axioms cell_entry
#print axioms coarse_invariance
#print axioms actual_block_coarse
end FractalCoarse
