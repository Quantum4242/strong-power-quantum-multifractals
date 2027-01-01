import FractalFiniteInfoEntropyRenyi
import FractalFiniteInfoEntropyPartition
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy
variable {S R T:Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]

lemma conjugate_moment (U:unitary (Matrix S S ℂ)) (A:Matrix S S ℂ)
    (h:A.PosSemidef) (α:ℝ) :
    moment (conjugate_psd U A h).isHermitian.eigenvalues α = moment h.isHermitian.eigenvalues α := by
  rw [←rootMoment_charpoly,←rootMoment_charpoly,conjugate_charpoly]

theorem ensemble_moment_low (A:R→Matrix S S ℂ) (h:∀ r,(A r).PosSemidef)
    (w:R→ℝ) (hw:∀ r,0≤w r) (hs:∑ r,w r=1)
    (hm:(∑ r,(w r:ℂ) • A r).IsHermitian) (α:ℝ) (hα:0≤α) (hα1:α≤1) :
    ∑ r,w r*moment (h r).isHermitian.eigenvalues α ≤ moment hm.eigenvalues α := by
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
    _ = ∑ r,w r*moment (hp r).isHermitian.eigenvalues α := by
      apply sum_congr rfl
      intro r _
      rw [conjugate_moment U (A r) (h r)]
    _ ≤ ∑ r,w r*moment (fun i=>(B r i i).re) α := by
      exact sum_le_sum fun r _=>mul_le_mul_of_nonneg_left
        (diagonal_moment_low _ _ (hp r).eigenvalues_nonneg _ hα hα1) (hw r)
    _ = ∑ i,∑ r,w r*(B r i i).re^α := by
      unfold moment
      simp_rw [Finset.mul_sum]
      exact sum_comm
    _ ≤ _ := by
      unfold moment
      apply sum_le_sum
      intro i _
      rw [he]
      apply (Real.concaveOn_rpow hα hα1).le_map_sum (fun r _=>hw r) hs
      intro r _
      rw [Set.mem_Ici,diagonal_mixture (B r) (hp r).isHermitian i]
      exact sum_nonneg fun j _=>mul_nonneg (diagLaw_nonneg _ _ _ _) ((hp r).eigenvalues_nonneg j)

theorem ensemble_moment_high_one (A:R→Matrix S S ℂ) (h:∀ r,(A r).PosSemidef)
    (w:R→ℝ) (hw:∀ r,0≤w r)
    (hm:(∑ r,(w r:ℂ) • A r).IsHermitian)
    (α:ℝ) (hα:1≤α) (r:R) :
    (w r)^α*moment (h r).isHermitian.eigenvalues α ≤ moment hm.eigenvalues α := by
  let U:=(h r).isHermitian.eigenvectorUnitary
  let M:=∑ j,(w j:ℂ) • A j
  have hM:M.PosSemidef:=by
    apply Matrix.posSemidef_sum
    intro j _
    exact (h j).smul (by exact_mod_cast hw j)
  let B:=conjugate U M
  have hp:B.PosSemidef:=conjugate_psd U M hM
  have hdiag (i:S): w r*(h r).isHermitian.eigenvalues i≤(B i i).re:=by
    have he:(B i i).re=∑ j,w j*(conjugate U (A j) i i).re:=by
      unfold B M conjugate
      rw [map_sum]
      simp only [map_smul, Matrix.sum_apply, Complex.re_sum,Matrix.smul_apply,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [he,←conjugate_diagonal (A r) (h r).isHermitian i]
    have hn (j:R):0≤(conjugate U (A j) i i).re:=by
      have hB:=conjugate_psd U (A j) (h j)
      rw [diagonal_mixture _ hB.isHermitian i]
      exact sum_nonneg fun k _=>mul_nonneg (diagLaw_nonneg _ _ _ _) (hB.eigenvalues_nonneg k)
    exact single_le_sum (fun j _=>mul_nonneg (hw j) (hn j)) (mem_univ r)
  calc
    _ = ∑ i,(w r*(h r).isHermitian.eigenvalues i)^α:=by
      unfold moment
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Real.mul_rpow (hw r) ((h r).eigenvalues_nonneg i)]
    _ ≤ moment (fun i=>(B i i).re) α:=by
      unfold moment
      exact sum_le_sum fun i _=>Real.rpow_le_rpow (mul_nonneg (hw r) ((h r).eigenvalues_nonneg i)) (hdiag i) (by linarith)
    _ ≤ moment hp.isHermitian.eigenvalues α:=diagonal_moment_high _ _ hp.eigenvalues_nonneg _ hα
    _ = _ := conjugate_moment U M hM α

#print axioms ensemble_moment_low
#print axioms ensemble_moment_high_one
end FractalFiniteInfoEntropy
