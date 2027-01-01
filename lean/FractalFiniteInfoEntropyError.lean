import FractalFiniteInfoEntropyContinuity

noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma unitary_entry_norm (U:unitary (Matrix S S ℂ)) (i j:S) :
    ‖(U:Matrix S S ℂ) i j‖≤1 := by
  have hu:=Unitary.coe_mul_star_self U
  have he:=congrArg (fun M:Matrix S S ℂ=>M i i) hu
  simp only [Matrix.mul_apply,Unitary.coe_star,Matrix.star_apply,Matrix.one_apply_eq,
    Complex.star_def,Complex.mul_conj,←Complex.ofReal_sum] at he
  have hs : ∑ k,Complex.normSq ((U:Matrix S S ℂ) i k)=1:=by exact_mod_cast he
  have hb:=Finset.single_le_sum (f:=fun k=>Complex.normSq ((U:Matrix S S ℂ) i k))
    (fun k _=>Complex.normSq_nonneg _) (mem_univ j)
  rw [hs,←Complex.sq_norm] at hb
  nlinarith [norm_nonneg ((U:Matrix S S ℂ) i j)]

lemma conjugate_entry_error (A:Matrix S S ℂ) (U:unitary (Matrix S S ℂ))
    (ε:ℝ) (hε:0≤ε) (h:∀ i j,‖A i j‖≤ε) (i j:S) :
    ‖conjugate U A i j‖≤(Fintype.card S:ℝ)^2*ε := by
  rw [conjugate,Unitary.conjStarAlgAut_star_apply]
  simp only [Matrix.mul_apply]
  calc
    _≤∑ k,‖(∑ l,(star (U:Matrix S S ℂ)) i l*A l k)*(U:Matrix S S ℂ) k j‖:=norm_sum_le _ _
    _≤∑ k,∑ l,ε:=by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro l _
      rw [norm_mul,Matrix.star_apply,Complex.star_def,Complex.norm_conj]
      calc
        _≤ε*1:=mul_le_mul
          (by simpa using mul_le_mul (unitary_entry_norm U l i) (h l k) (norm_nonneg _) (by norm_num))
          (unitary_entry_norm U k j) (norm_nonneg _) hε
        _=ε:=mul_one _
    _=_:=by simp [pow_two,mul_assoc]

lemma negMulLog_sqrt_bound (δ:ℝ) (hδ:0≤δ) : Real.negMulLog δ≤2*Real.sqrt δ := by
  rcases eq_or_lt_of_le hδ with rfl|hδ
  · simp
  have hs:=Real.sqrt_pos.2 hδ
  have h:=Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at h
  have hm:=mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg δ)
  rw [mul_sub,mul_inv_cancel₀ hs.ne',mul_one] at hm
  have hl:=mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg δ)
  have hh : Real.log δ = 2*Real.log (Real.sqrt δ) := by
    conv_lhs=>rw [←Real.sq_sqrt hδ.le,Real.log_pow]
    norm_num
  change -δ*Real.log δ≤2*Real.sqrt δ
  rw [hh]
  nlinarith [Real.sq_sqrt hδ.le]

/-- Entrywise exponentially small density errors on a polynomial-size
spectral histogram space imply small actual entropy errors. The bound
does not require a lower bound on the nonzero eigenvalues. -/
theorem spectral_entropy_error [Nonempty S]
    (A B:Matrix S S ℂ) (ha:A.PosSemidef) (hb:B.PosSemidef)
    (hta:A.trace=1) (htb:B.trace=1) (ε:ℝ) (hε:0≤ε)
    (he:∀ i j,‖A i j-B i j‖≤ε) :
    |spectralEntropy A ha.isHermitian-spectralEntropy B hb.isHermitian|≤
      2*Real.sqrt ((Fintype.card S:ℝ)^3*ε)+
      (Fintype.card S:ℝ)^3*ε*(Real.log (Fintype.card S:ℝ)+1) := by
  have hbnd (A B:Matrix S S ℂ) (ha:A.PosSemidef) (hb:B.PosSemidef)
      (hta:A.trace=1) (htb:B.trace=1) (he:∀ i j,‖A i j-B i j‖≤ε) :
      spectralEntropy A ha.isHermitian-spectralEntropy B hb.isHermitian≤
        2*Real.sqrt ((Fintype.card S:ℝ)^3*ε)+
        (Fintype.card S:ℝ)^3*ε*(Real.log (Fintype.card S:ℝ)+1) := by
    let U:=hb.isHermitian.eigenvectorUnitary
    let δ:=∑ i,|((conjugate U A) i i).re-hb.isHermitian.eigenvalues i|
    have hd:0≤δ:=sum_nonneg fun i _=>abs_nonneg _
    have hdle : δ≤(Fintype.card S:ℝ)^3*ε := by
      unfold δ
      simp_rw [←conjugate_diagonal B hb.isHermitian]
      calc
        _≤∑ i,(Fintype.card S:ℝ)^2*ε:=by
          apply sum_le_sum
          intro i _
          rw [←Complex.sub_re]
          have hsub:conjugate U (A-B)=conjugate U A-conjugate U B :=
            map_sub (Unitary.conjStarAlgAut ℂ _ (star U)) A B
          have hh : ‖(conjugate U A) i i-(conjugate U B) i i‖≤(Fintype.card S:ℝ)^2*ε := by
            have h:=conjugate_entry_error (A-B) U ε hε he i i
            rw [hsub] at h
            exact h
          exact (Complex.abs_re_le_norm _).trans hh
        _=_:=by simp [pow_succ,mul_assoc,mul_comm,mul_left_comm]
    have h₀ : 0≤Real.log (Fintype.card S:ℝ)+1:=by
      have hc : (1:ℝ)≤Fintype.card S:=by exact_mod_cast Fintype.card_pos
      linarith [Real.log_nonneg hc]
    have hcont:=spectral_entropy_continuity_one_side A B ha hb hta htb
    change _≤Real.negMulLog δ+δ*(Real.log (Fintype.card S:ℝ)+1) at hcont
    exact hcont.trans (add_le_add ((negMulLog_sqrt_bound δ hd).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdle) (by norm_num)))
      (mul_le_mul_of_nonneg_right hdle h₀))
  rw [abs_le]
  exact ⟨by linarith [hbnd B A hb ha htb hta (fun i j=>by rw [norm_sub_rev]; exact he i j)],
    hbnd A B ha hb hta htb he⟩

#print axioms unitary_entry_norm
#print axioms conjugate_entry_error
#print axioms negMulLog_sqrt_bound
#print axioms spectral_entropy_error
end FractalFiniteInfoEntropy
