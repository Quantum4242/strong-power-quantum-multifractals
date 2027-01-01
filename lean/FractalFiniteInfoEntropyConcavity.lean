import FractalFiniteInfoEntropyMixture

noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

def conjugate (U:unitary (Matrix S S ℂ)) (A:Matrix S S ℂ) : Matrix S S ℂ :=
  Unitary.conjStarAlgAut ℂ _ (star U) A

lemma conjugate_psd (U:unitary (Matrix S S ℂ)) (A:Matrix S S ℂ)
    (h:A.PosSemidef) : (conjugate U A).PosSemidef := by
  rw [conjugate,Unitary.conjStarAlgAut_star_apply]
  exact h.conjTranspose_mul_mul_same (U:Matrix S S ℂ)

lemma conjugate_charpoly (U:unitary (Matrix S S ℂ)) (A:Matrix S S ℂ) :
    (conjugate U A).charpoly=A.charpoly := by
  rw [conjugate,Unitary.conjStarAlgAut_star_apply,Matrix.charpoly_mul_comm,
    ←Matrix.mul_assoc,←Unitary.coe_star,Unitary.coe_mul_star_self,one_mul]

lemma conjugate_entropy (U:unitary (Matrix S S ℂ)) (A:Matrix S S ℂ)
    (h:A.PosSemidef) :
    spectralEntropy (conjugate U A) (conjugate_psd U A h).isHermitian =
      spectralEntropy A h.isHermitian := by
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,conjugate_charpoly]

lemma conjugate_diagonal (A:Matrix S S ℂ) (h:A.IsHermitian) (i:S) :
    (conjugate h.eigenvectorUnitary A i i).re=h.eigenvalues i := by
  unfold conjugate
  rw [h.conjStarAlgAut_star_eigenvectorUnitary,Matrix.diagonal_apply_eq]
  rfl

/-- Finite ensemble lower entropy bound, derived in the eigenbasis of the
actual mixture using scalar Jensen and unitary invariance. -/
theorem ensemble_entropy_lower (A:R→Matrix S S ℂ) (h:∀ r,(A r).PosSemidef)
    (w:R→ℝ) (hw:∀ r,0≤w r) (hs:∑ r,w r=1)
    (hm:(∑ r,(w r:ℂ) • A r).IsHermitian) :
    ∑ r,w r*spectralEntropy (A r) (h r).isHermitian ≤
      spectralEntropy (∑ r,(w r:ℂ) • A r) hm := by
  let U:=hm.eigenvectorUnitary
  let B:=fun r=>conjugate U (A r)
  have hp : ∀ r,(B r).PosSemidef:=fun r=>conjugate_psd U (A r) (h r)
  have he : ∀ i,hm.eigenvalues i=∑ r,w r*(B r i i).re := by
    intro i
    rw [←conjugate_diagonal _ hm i]
    unfold conjugate
    rw [map_sum]
    simp only [map_smul, Matrix.sum_apply, Complex.re_sum,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  calc
    _ = ∑ r,w r*spectralEntropy (B r) (hp r).isHermitian := by
      apply Finset.sum_congr rfl
      intro r _
      rw [conjugate_entropy U (A r) (h r)]
    _ ≤ ∑ r,w r*entropy (fun i=>(B r i i).re) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left (diagonal_entropy _ _ (hp r).eigenvalues_nonneg) (hw r)
    _ = ∑ i,∑ r,w r*Real.negMulLog (B r i i).re := by
      unfold entropy
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := by
      unfold spectralEntropy entropy
      apply Finset.sum_le_sum
      intro i _
      rw [he]
      apply Real.concaveOn_negMulLog.le_map_sum (fun r _=>hw r) hs
      intro r _
      rw [Set.mem_Ici,diagonal_mixture (B r) (hp r).isHermitian i]
      exact Finset.sum_nonneg fun j _=>mul_nonneg (diagLaw_nonneg _ _ _ _) ((hp r).eigenvalues_nonneg j)

#print axioms conjugate_psd
#print axioms conjugate_charpoly
#print axioms conjugate_entropy
#print axioms ensemble_entropy_lower
end FractalFiniteInfoEntropy
