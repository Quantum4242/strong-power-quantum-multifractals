import FractalLogBasis

/-! The sharp repeated-start return law for an arbitrary finite Hermitian base. -/
noncomputable section
open FractalSignedLattice FractalLatticeMoment FractalRankReturn FractalRowLimit
open FractalFourierCube FractalProduct FractalCesaro
open Finset Real Filter
open scoped Topology
namespace FractalT3
variable {S : Type*} [Fintype S] {r : ℕ}

/-- Theorem 3 in ratio form. The normalizing factor is
τ (4πn)^(r/2) sqrt(det Σ). -/
theorem ratio_one (p : S → ℝ) (a : S → Label r) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hf : Full p a) :
    Tendsto (fun n : ℕ => tau p a * (√(4*π*n))^r * √(covariance p a).det *
      signedCollision p a n) atTop (𝓝 1) := by
  have hd : 0 < (covariance p a).det :=
    (cov_pos p (unsigned a) hp (axes_unsigned p a hf)).det_pos
  have ht : 0 < tau p a := by unfold tau; split <;> norm_num
  have h := (local_limit p a hp hs hf).const_mul (tau p a * (2*√π)^r * √(covariance p a).det)
  rw [mul_one_div_cancel (by positivity)] at h
  refine h.congr fun n => ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4*π),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)],mul_pow]
  ring

variable [DecidableEq S]

open Classical in
def returnAverage {K : Type*} [Fintype K] (B : Matrix S S ℂ) (x : K → S) (T : ℝ) :=
  avg (fun t => (Complex.normSq (CyclePilotMatrix.evolution (strongAdj B) t x x) : ℂ)) T

theorem average_limit {K : Type*} [Fintype K] (B : Matrix S S ℂ) (hB : B.IsHermitian) (x : K → S) :
    Tendsto (returnAverage B x) atTop (𝓝 (row B hB x x : ℂ)) :=
  row_tendsto B hB x x

theorem physical_mean (B : Matrix S S ℂ) (hB : B.IsHermitian) (x : S)
    (hw : 0 < weight B hB x) (n : ℕ) :
    Tendsto (returnAverage B (fun _ : Fin n => x))
      atTop (𝓝 (((1-weight B hB x^n)^2 + weight B hB x^(2*n)*collisionProb B hB x n : ℝ):ℂ)) := by
  rw [←repeated_return_collision B hB x hw n]
  exact average_limit B hB (fun _ : Fin n => x)

/-- No lattice, spectral gap, asymptotic estimate, or choice of diagonalizing
basis is required as an input. The returned labels realize the visible ratios
faithfully and their free projection generates the entire integer lattice. -/
theorem spectral_rank_return (B : Matrix S S ℂ) (hB : B.IsHermitian) (x : S)
    (hw : 0 < weight B hB x) :
    let p := visibleLaw B hB x
    ∃ (r : ℕ) (a : S → Label r) (L : (Fin r → ℤ) →ₗ[ℤ] ℝ) (j : S),
      0 < p j ∧ a j = 0 ∧ Function.Injective (decode L) ∧ Full p a ∧
      (∀ i, p i ≠ 0 → hB.eigenvalues i =
        hB.eigenvalues j * decode L (Multiplicative.ofAdd (a i))) ∧
      (covariance p a).PosDef ∧
      (∀ n, row B hB (fun _ : Fin n => x) (fun _ => x) =
        (1-weight B hB x^n)^2 + weight B hB x^(2*n)*collisionProb B hB x n) ∧
      Tendsto (fun n : ℕ => tau p a * (√(4*π*n))^r * √(covariance p a).det *
        collisionProb B hB x n) atTop (𝓝 1) := by
  let p := visibleLaw B hB x
  have hp := visibleLaw_nonneg B hB x
  have hs := visibleLaw_sum B hB x hw
  have hn (i : S) (hi : p i ≠ 0) : hB.eigenvalues i ≠ 0 :=
    fun e => hi (visibleLaw_zero B hB x i e)
  obtain ⟨r,a,L,j,hj,h0,hl,hf,ha⟩ := log_basis p hB.eigenvalues hp hs hn
  have hi := decode_injective L hl
  refine ⟨r,a,L,j,hj,h0,hi,hf,ha,cov_pos p (unsigned a) hp (axes_unsigned p a hf),
    repeated_return_collision B hB x hw,?_⟩
  refine (ratio_one p a hp hs hf).congr fun n => ?_
  rw [signedCollision_product _ _ _ (decode L) hi _ (hn j hj.ne') ha]
  rfl

#print axioms ratio_one
#print axioms physical_mean
#print axioms spectral_rank_return
end FractalT3
