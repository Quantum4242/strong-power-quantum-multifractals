import FractalFiniteInfoEntropyMixedFlags

noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

def normalizedBlock (A:Matrix S S ℂ) (f:S→R) (r:R) : Matrix S S ℂ :=
  fun i j=>if f i=r ∧ f j=r then A i j/(mixedPartWeight A f r:ℂ) else 0

lemma normalizedBlock_gram (A:Matrix S S ℂ) (h:A.PosSemidef)
    (f:S→R) (r:R) (hr:0<mixedPartWeight A f r) :
    let C:=flagBlock (partMatrix (sqrtFactor A h.isHermitian)ᴴ f) r
    Cᴴ*C=normalizedBlock A f r := by
  dsimp only
  let C:=sqrtFactor A h.isHermitian
  have hC:C*Cᴴ=A :=sqrtFactor_gram A h.isHermitian h.eigenvalues_nonneg
  have hw : flagWeight (partMatrix Cᴴ f) r=mixedPartWeight A f r :=
    mixedPartWeight_eq A h.isHermitian h.eigenvalues_nonneg f r
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,flagBlock,partMatrix,
    hw,normalizedBlock]
  by_cases hi:f i=r <;> by_cases hj:f j=r
  · simp only [hi,hj,if_true]
    have hA := congrArg (fun M:Matrix S S ℂ=>M i j) hC
    rw [Matrix.mul_apply] at hA
    simp only [Matrix.conjTranspose_apply,Complex.star_def] at hA
    rw [←hA,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    have hn:(Real.sqrt (mixedPartWeight A f r):ℂ)≠0:=by
      exact_mod_cast (Real.sqrt_pos.2 hr).ne'
    have hd (z:ℂ) (s:ℝ) : conj (z/(s:ℂ))=conj z/(s:ℂ) := by simp
    rw [hd,starRingEnd_self_apply]
    have hh : (Real.sqrt (mixedPartWeight A f r):ℂ)*(Real.sqrt (mixedPartWeight A f r):ℂ) =
      (mixedPartWeight A f r:ℂ):=by rw [←Complex.ofReal_mul,Real.mul_self_sqrt hr.le]
    rw [div_mul_div_comm,show flagWeight (partMatrix (sqrtFactor A h.isHermitian)ᴴ f) r=mixedPartWeight A f r from hw,hh]
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]

lemma normalizedBlock_psd (A:Matrix S S ℂ) (h:A.PosSemidef)
    (f:S→R) (r:R) (hr:0<mixedPartWeight A f r) :
    (normalizedBlock A f r).PosSemidef := by
  rw [←normalizedBlock_gram A h f r hr]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem mixed_block_entropy_sandwich (A:Matrix S S ℂ) (h:A.PosSemidef)
    (ht:A.trace=1) (f:S→R) (hr:∀ r,0<mixedPartWeight A f r) :
    let innerEntropy:=∑ r,mixedPartWeight A f r*
      spectralEntropy (normalizedBlock A f r) (normalizedBlock_psd A h f r (hr r)).isHermitian
    innerEntropy≤spectralEntropy A h.isHermitian ∧
    spectralEntropy A h.isHermitian≤entropy (mixedPartWeight A f)+innerEntropy := by
  dsimp only
  have hh:=mixed_partition_entropy_sandwich A h ht f hr
  dsimp only at hh
  have he (r:R) : spectralEntropy (flagDensity (partMatrix (sqrtFactor A h.isHermitian)ᴴ f) r)
      (flagDensity_psd (partMatrix (sqrtFactor A h.isHermitian)ᴴ f) r).isHermitian=
      spectralEntropy (normalizedBlock A f r) (normalizedBlock_psd A h f r (hr r)).isHermitian := by
    unfold flagDensity
    rw [gram_entropy,←rootEntropy_charpoly,←rootEntropy_charpoly,normalizedBlock_gram A h f r (hr r)]
  simpa only [he] using hh

#print axioms normalizedBlock_gram
#print axioms normalizedBlock_psd
#print axioms mixed_block_entropy_sandwich
end FractalFiniteInfoEntropy
