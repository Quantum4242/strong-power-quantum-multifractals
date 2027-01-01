import FractalFiniteInfoEntropyPartition

noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma negMulLog_diff_bound (x y:ℝ) (hx:0≤x) (hy:0≤y)
    (hxy:y≤x) (hx1:x≤1) :
    |Real.negMulLog x-Real.negMulLog y|≤Real.negMulLog (x-y)+(x-y) := by
  have h₁ := entropy_pair_lower y (x-y) hy (sub_nonneg.mpr hxy)
  rw [show y+(x-y)=x by ring] at h₁
  have h₂ : Real.negMulLog y-Real.negMulLog x≤x-y := by
    by_cases hy0:y=0
    · rw [hy0,Real.negMulLog_zero]
      linarith [Real.negMulLog_nonneg hx hx1]
    · have hypos:=lt_of_le_of_ne hy (Ne.symm hy0)
      have hxpos:=hypos.trans_le hxy
      have hh := Real.log_le_sub_one_of_pos (div_pos hxpos hypos)
      rw [Real.log_div hxpos.ne' hypos.ne'] at hh
      have hh' := mul_le_mul_of_nonneg_left hh hy
      have hdiv:y*(x/y-1)=x-y:=by field_simp
      rw [hdiv] at hh'
      have hl:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (Real.log_nonpos hx hx1)
      simp only [Real.negMulLog_def]
      nlinarith
  rw [abs_le]
  have hd:=Real.negMulLog_nonneg (sub_nonneg.mpr hxy) (by linarith)
  constructor <;> linarith

lemma entropy_l1_bound (p q:S→ℝ) (hp:∀ i,0≤p i) (hq:∀ i,0≤q i)
    (hp1:∀ i,p i≤1) (hq1:∀ i,q i≤1) :
    |entropy p-entropy q|≤entropy (fun i=>|p i-q i|)+∑ i,|p i-q i| := by
  unfold entropy
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  rcases le_total (q i) (p i) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact negMulLog_diff_bound _ _ (hp i) (hq i) h (hp1 i)
  · rw [abs_sub_comm (Real.negMulLog (p i)),abs_sub_comm (p i),abs_of_nonneg (sub_nonneg.mpr h)]
    exact negMulLog_diff_bound _ _ (hq i) (hp i) h (hq1 i)

theorem entropy_l1_dimension [Nonempty S] (p q:S→ℝ) (hp:∀ i,0≤p i) (hq:∀ i,0≤q i)
    (hp1:∀ i,p i≤1) (hq1:∀ i,q i≤1) :
    let δ:=∑ i,|p i-q i|
    |entropy p-entropy q|≤Real.negMulLog δ+δ*(Real.log (Fintype.card S:ℝ)+1) := by
  dsimp only
  apply (entropy_l1_bound p q hp hq hp1 hq1).trans
  have h:= entropy_subprob_bound (fun i=>|p i-q i|) (fun i=>abs_nonneg _)
  linarith

lemma conjugate_trace (U:unitary (Matrix S S ℂ)) (A:Matrix S S ℂ) :
    (conjugate U A).trace=A.trace := by
  rw [conjugate,Unitary.conjStarAlgAut_star_apply,Matrix.trace_mul_comm,
    ←Matrix.mul_assoc,←Unitary.coe_star,Unitary.coe_mul_star_self,one_mul]

lemma diagonal_probability (A:Matrix S S ℂ) (h:A.PosSemidef) (ht:A.trace=1) :
    (∀ i,0≤(A i i).re) ∧ ∑ i,(A i i).re=1 ∧ ∀ i,(A i i).re≤1 := by
  have hp : ∀ i,0≤(A i i).re := by
    intro i
    rw [diagonal_mixture A h.isHermitian i]
    exact Finset.sum_nonneg fun j _=>mul_nonneg (diagLaw_nonneg _ _ _ _) (h.eigenvalues_nonneg j)
  have hs : ∑ i,(A i i).re=1 := by
    apply_fun Complex.re at ht
    simpa [Matrix.trace,Matrix.diag,Complex.re_sum] using ht
  exact ⟨hp,hs,fun i=>by rw [←hs]; exact single_le_sum (fun i _=>hp i) (mem_univ i)⟩

/-- One-sided von Neumann continuity through the diagonal L1 error in
the eigenbasis of the comparator, avoiding any spectral perturbation
assumption. Swap A and B for the opposite inequality. -/
theorem spectral_entropy_continuity_one_side [Nonempty S]
    (A B:Matrix S S ℂ) (ha:A.PosSemidef) (hb:B.PosSemidef)
    (hta:A.trace=1) (htb:B.trace=1) :
    let U:=hb.isHermitian.eigenvectorUnitary
    let δ:=∑ i,|((conjugate U A) i i).re-hb.isHermitian.eigenvalues i|
    spectralEntropy A ha.isHermitian - spectralEntropy B hb.isHermitian ≤
      Real.negMulLog δ+δ*(Real.log (Fintype.card S:ℝ)+1) := by
  dsimp only
  let U:=hb.isHermitian.eigenvectorUnitary
  let A':=conjugate U A
  let B':=conjugate U B
  have ha':A'.PosSemidef:=conjugate_psd U A ha
  have hb':B'.PosSemidef:=conjugate_psd U B hb
  obtain ⟨hp,hs,hp1⟩:=diagonal_probability A' ha' ((conjugate_trace U A).trans hta)
  obtain ⟨hq,hqs,hq1⟩:=diagonal_probability B' hb' ((conjugate_trace U B).trans htb)
  have he : (fun i=>(B' i i).re)=hb.isHermitian.eigenvalues := by
    funext i
    exact conjugate_diagonal B hb.isHermitian i
  have hh:=entropy_l1_dimension (fun i=>(A' i i).re) (fun i=>(B' i i).re) hp hq hp1 hq1
  dsimp only at hh
  simp_rw [show ∀ i,(B' i i).re=hb.isHermitian.eigenvalues i from fun i=>congrFun he i] at hh
  have hspec:=diagonal_entropy A' ha'.isHermitian ha'.eigenvalues_nonneg
  rw [conjugate_entropy U A ha] at hspec
  exact (sub_le_sub_right hspec _).trans ((le_abs_self _).trans hh)

#print axioms negMulLog_diff_bound
#print axioms entropy_l1_dimension
#print axioms diagonal_probability
#print axioms spectral_entropy_continuity_one_side
end FractalFiniteInfoEntropy
