import FractalFiniteInfoEntropyQMIContinuity

noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
variable {S R K : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype K] [DecidableEq K]

lemma leftFastMass_pair (a:S→ℂ) (b:R→ℂ) (f:R→K) (g:K→S→Fin 3) :
    leftFastMass a b f g =
      ∑ i,∑ j,if g (f j) i=1 then Complex.normSq (a i)*Complex.normSq (b j) else 0 := by
  unfold leftFastMass partMass
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (f j)]
  · simp
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  · intro r _ h
    simp [Ne.symm h]
  · simp

lemma leftShellMass_pair (a:S→ℂ) (b:R→ℂ) (f:R→K) (g:K→S→Fin 3) :
    leftShellMass a b f g =
      ∑ i,∑ j,if g (f j) i=2 then Complex.normSq (a i)*Complex.normSq (b j) else 0 := by
  unfold leftShellMass partMass
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (f j)]
  · simp
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  · intro r _ h
    simp [Ne.symm h]
  · simp

/-- If log bins classify each product as definitely slow or definitely
fast except for shell pairs, the weighted fast probability differs
from the true joint threshold probability by at most the shell mass. -/
theorem binFast_pair_sandwich (a:S→ℂ) (b:R→ℂ) (f:R→K) (g:K→S→Fin 3)
    (P:S→R→Prop) [∀ i j,Decidable (P i j)]
    (hslow:∀ i j,g (f j) i=0 → ¬P i j)
    (hfast:∀ i j,g (f j) i=1 → P i j) :
    leftFastMass a b f g ≤ (∑ i,∑ j,if P i j then Complex.normSq (a i)*Complex.normSq (b j) else 0) ∧
    (∑ i,∑ j,if P i j then Complex.normSq (a i)*Complex.normSq (b j) else 0) ≤
      leftFastMass a b f g+leftShellMass a b f g := by
  rw [leftFastMass_pair,leftShellMass_pair]
  constructor
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases h:g (f j) i=1
    · simp [h,hfast i j h]
    · simp only [h,ite_false]
      exact ite_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) le_rfl
  · rw [←Finset.sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [←Finset.sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hn:0≤Complex.normSq (a i)*Complex.normSq (b j):=
      mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have hh : g (f j) i=0 ∨ g (f j) i=1 ∨ g (f j) i=2 := by
      generalize g (f j) i=x
      fin_cases x <;> simp
    rcases hh with h|h|h
    · simp [h,hslow i j h]
    · simp [h,hfast i j h]
    · by_cases hP:P i j <;> simp [h,hP,hn]

#print axioms leftFastMass_pair
#print axioms leftShellMass_pair
#print axioms binFast_pair_sandwich
end FractalFiniteInfoEntropy
