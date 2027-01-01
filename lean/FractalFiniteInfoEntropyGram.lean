import FractalFiniteInfoEntropySpectrum
import FractalPairEntropy

noncomputable section
open Classical Finset Polynomial
open scoped Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

theorem gram_entropy (B:Matrix S R ℂ) :
    spectralEntropy (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B) =
      spectralEntropy (Bᴴ*B) (Matrix.isHermitian_conjTranspose_mul_self B) := by
  have h:=Matrix.charpoly_mul_comm' B Bᴴ
  have hh:=congrArg rootEntropy h
  rw [rootEntropy_mul_X _ (Matrix.charpoly_monic _).ne_zero,
      rootEntropy_mul_X _ (Matrix.charpoly_monic _).ne_zero,
      rootEntropy_charpoly _ (Matrix.isHermitian_mul_conjTranspose_self B),
      rootEntropy_charpoly _ (Matrix.isHermitian_conjTranspose_mul_self B)] at hh
  exact hh

def rootMoment (P:ℂ[X]) (α:ℝ) : ℝ :=
  (P.roots.map (fun z=> z.re^α)).sum

theorem rootMoment_charpoly (A:Matrix S S ℂ) (h:A.IsHermitian) (α:ℝ) :
    rootMoment A.charpoly α = moment h.eigenvalues α := by
  unfold rootMoment moment
  rw [h.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  rfl

theorem rootMoment_mul_X (P:ℂ[X]) (hp:P≠0) (n:ℕ) (α:ℝ) (hα:0<α) :
    rootMoment (X^n*P) α=rootMoment P α := by
  unfold rootMoment
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp),
    Polynomial.roots_X_pow,Multiset.map_add,Multiset.sum_add,Multiset.map_nsmul,Multiset.sum_nsmul]
  simp [Real.zero_rpow hα.ne']

theorem gram_moment (B:Matrix S R ℂ) (α:ℝ) (hα:0<α) :
    moment (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues α =
      moment (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues α := by
  have h:=Matrix.charpoly_mul_comm' B Bᴴ
  have hh:=congrArg (fun P=>rootMoment P α) h
  rw [rootMoment_mul_X _ (Matrix.charpoly_monic _).ne_zero _ _ hα,
      rootMoment_mul_X _ (Matrix.charpoly_monic _).ne_zero _ _ hα,
      rootMoment_charpoly _ (Matrix.isHermitian_mul_conjTranspose_self B),
      rootMoment_charpoly _ (Matrix.isHermitian_conjTranspose_mul_self B)] at hh
  exact hh

/-- A pure trajectory has the same entanglement entropy on both cuts. -/
theorem actual_entropy_symmetric (B:Matrix S R ℂ) (α:ℝ) (hα:0<α) :
    renyi (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues α =
      renyi (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues α := by
  unfold renyi
  rw [gram_moment B α hα]

theorem diagonal_moment_high (A:Matrix S S ℂ) (h:A.IsHermitian)
    (hp:∀ j,0≤h.eigenvalues j) (α:ℝ) (hα:1≤α) :
    moment (fun i=>(A i i).re) α≤moment h.eigenvalues α := by
  unfold moment
  calc
    ∑ i,((A i i).re)^α ≤ ∑ i,∑ j,diagLaw A h i j*(h.eigenvalues j)^α := by
      apply Finset.sum_le_sum
      intro i _
      change (A i i).re^α≤_
      rw [diagonal_mixture A h i]
      exact (convexOn_rpow hα).map_sum_le
        (fun j _=>diagLaw_nonneg A h i j) (diagLaw_row A h i) (fun j _=>hp j)
    _ = ∑ j,∑ i,diagLaw A h i j*(h.eigenvalues j)^α := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_mul,diagLaw_col,one_mul]

theorem diagonal_moment_low (A:Matrix S S ℂ) (h:A.IsHermitian)
    (hp:∀ j,0≤h.eigenvalues j) (α:ℝ) (hα:0≤α) (hα1:α≤1) :
    moment h.eigenvalues α≤moment (fun i=>(A i i).re) α := by
  unfold moment
  calc
    ∑ j,(h.eigenvalues j)^α = ∑ j,∑ i,diagLaw A h i j*(h.eigenvalues j)^α := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_mul,diagLaw_col,one_mul]
    _ = ∑ i,∑ j,diagLaw A h i j*(h.eigenvalues j)^α := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      change _ ≤ (A i i).re^α
      rw [diagonal_mixture A h i]
      exact (Real.concaveOn_rpow hα hα1).le_map_sum
        (fun j _=>diagLaw_nonneg A h i j) (diagLaw_row A h i) (fun j _=>hp j)

#print axioms gram_entropy
#print axioms gram_moment
#print axioms actual_entropy_symmetric
#print axioms diagonal_moment_high
#print axioms diagonal_moment_low
end FractalFiniteInfoEntropy
