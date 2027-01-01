import FractalFiniteInfoEntropyFlags

noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S R T : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]

def partMatrix (B:Matrix S T ℂ) (f:T→R) : Matrix S (R×T) ℂ :=
  fun i z=>if f z.2=z.1 then B i z.2 else 0

lemma partMatrix_gram (B:Matrix S T ℂ) (f:T→R) :
    partMatrix B f*(partMatrix B f)ᴴ = B*Bᴴ := by
  ext i k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Fintype.sum_prod_type,partMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (f j)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

lemma partMatrix_norm (B:Matrix S T ℂ) (f:T→R) :
    ∑ i,∑ z,Complex.normSq (partMatrix B f i z)=∑ i,∑ j,Complex.normSq (B i j) := by
  simp only [Fintype.sum_prod_type,partMatrix]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (f j)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- Arbitrary partitions of spectral coordinates, of unequal block sizes,
are valid pure-state flags. The duplicated zero-padding index changes
neither the physical reduced density nor the flag masses. -/
theorem partition_entropy_sandwich (B:Matrix S T ℂ) (f:T→R)
    (hr:∀ r,0<flagWeight (partMatrix B f) r)
    (hn:∑ i,∑ j,Complex.normSq (B i j)=1) :
    let innerEntropy:=∑ r,flagWeight (partMatrix B f) r*
      spectralEntropy (flagDensity (partMatrix B f) r) (flagDensity_psd (partMatrix B f) r).isHermitian
    innerEntropy≤spectralEntropy (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B) ∧
    spectralEntropy (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B)≤
      entropy (flagWeight (partMatrix B f))+innerEntropy := by
  have h:=flag_entropy_sandwich (partMatrix B f) hr ((partMatrix_norm B f).trans hn)
  have he : spectralEntropy (partMatrix B f*(partMatrix B f)ᴴ)
      (Matrix.isHermitian_mul_conjTranspose_self _) =
    spectralEntropy (B*Bᴴ) (Matrix.isHermitian_mul_conjTranspose_self B) := by
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,partMatrix_gram]
  rw [he] at h
  exact h

#print axioms partMatrix_gram
#print axioms partMatrix_norm
#print axioms partition_entropy_sandwich
end FractalFiniteInfoEntropy
