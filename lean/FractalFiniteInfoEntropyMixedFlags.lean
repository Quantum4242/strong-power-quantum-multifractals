import FractalFiniteInfoEntropyError

noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

def sqrtFactor (A:Matrix S S ℂ) (h:A.IsHermitian) : Matrix S S ℂ :=
  (h.eigenvectorUnitary : Matrix S S ℂ)*Matrix.diagonal (fun j=>(Real.sqrt (h.eigenvalues j):ℂ))

lemma sqrtFactor_gram (A:Matrix S S ℂ) (h:A.IsHermitian) (hp:∀ j,0≤h.eigenvalues j) :
    sqrtFactor A h*(sqrtFactor A h)ᴴ=A := by
  unfold sqrtFactor
  rw [Matrix.conjTranspose_mul,Matrix.diagonal_conjTranspose]
  change (_ * Matrix.diagonal (fun j=>(Real.sqrt (h.eigenvalues j):ℂ)))*(Matrix.diagonal (fun j=>conj (Real.sqrt (h.eigenvalues j):ℂ))*_) = A
  simp only [Complex.conj_ofReal]
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _) _,
      Matrix.diagonal_mul_diagonal]
  have hd : (fun j=>(Real.sqrt (h.eigenvalues j):ℂ)* (Real.sqrt (h.eigenvalues j):ℂ))=
    (RCLike.ofReal ∘ h.eigenvalues) := by
    funext j
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (hp j)]
    rfl
  rw [hd,←Matrix.mul_assoc]
  exact (h.spectral_theorem).symm

def mixedPartWeight (A:Matrix S S ℂ) (f:S→R) (r:R) : ℝ :=
  ∑ i,if f i=r then (A i i).re else 0

lemma mixedPartWeight_eq (A:Matrix S S ℂ) (h:A.IsHermitian)
    (hp:∀ j,0≤h.eigenvalues j) (f:S→R) (r:R) :
    flagWeight (partMatrix (sqrtFactor A h)ᴴ f) r = mixedPartWeight A f r := by
  unfold flagWeight partMatrix mixedPartWeight
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj:f j=r
  · simp only [hj,if_true,Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_conj]
    have he:=congrArg (fun M:Matrix S S ℂ=>(M j j).re) (sqrtFactor_gram A h hp)
    rw [Matrix.mul_apply,Complex.re_sum] at he
    simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re] at he
    exact he
  · simp [hj]

/-- Mixed-state flag sandwich through an actual purification; this
handles the shell of small trace weight without a dimension-amplified
entrywise error. The inner entropy is that of the normalized projected
purification and hence of the same nonzero spectrum in the physical
projected block. -/
theorem mixed_partition_entropy_sandwich (A:Matrix S S ℂ) (h:A.PosSemidef)
    (ht:A.trace=1) (f:S→R) (hr:∀ r,0<mixedPartWeight A f r) :
    let B:=(partMatrix (sqrtFactor A h.isHermitian)ᴴ f)
    let innerEntropy:=∑ r,mixedPartWeight A f r*
      spectralEntropy (flagDensity B r) (flagDensity_psd B r).isHermitian
    innerEntropy≤spectralEntropy A h.isHermitian ∧
    spectralEntropy A h.isHermitian≤entropy (mixedPartWeight A f)+innerEntropy := by
  dsimp only
  let C:=sqrtFactor A h.isHermitian
  let B:=partMatrix Cᴴ f
  have hC : C*Cᴴ=A := sqrtFactor_gram A h.isHermitian h.eigenvalues_nonneg
  have hnorm : ∑ i,∑ j,Complex.normSq (Cᴴ i j)=1 := by
    simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_conj]
    rw [Finset.sum_comm]
    have hh:=gram_trace_norm C
    rw [hC,ht] at hh
    exact_mod_cast hh.symm
  have hw : flagWeight B=mixedPartWeight A f := by
    funext r
    exact mixedPartWeight_eq A h.isHermitian h.eigenvalues_nonneg f r
  have hs:=partition_entropy_sandwich Cᴴ f (fun r=>by rw [hw]; exact hr r) hnorm
  have he : spectralEntropy (Cᴴ*(Cᴴ)ᴴ) (Matrix.isHermitian_mul_conjTranspose_self _) =
      spectralEntropy A h.isHermitian := by
    rw [gram_entropy,←rootEntropy_charpoly,←rootEntropy_charpoly,Matrix.conjTranspose_conjTranspose,hC]
  rw [he,hw] at hs
  exact hs

#print axioms sqrtFactor_gram
#print axioms mixedPartWeight_eq
#print axioms mixed_partition_entropy_sandwich
end FractalFiniteInfoEntropy
