import FractalPerron

/-! Projection onto a block of repeated coordinates. The invisible-zero
case has a mixture marginal away from the initial word, irrespective of
all other slots. The visible-zero case only needs the full return atom. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace FractalMarginal
open FractalHaar FractalHaarPhysical FractalBridge FractalSpectral FractalPhysicalLimit
open FractalRowLimit FractalMixtureLimit FractalEmpirical
variable {V I J:Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]

def jointOverlap {W:Type*} [Fintype W] (R S:W→ℝ) : ℝ :=
  ∑ y,min (R y) (S y)

theorem overlap_eq_one_sub_tv {W:Type*} [Fintype W] (R S:W→ℝ)
    (hR:∑ w,R w=1) (hS:∑ w,S w=1) :
    jointOverlap R S=1-(∑ w,|R w-S w|)/2 := by
  have he (w:W) : |R w-S w|=R w+S w-2*min (R w) (S w) := by
    rcases le_total (R w) (S w) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  unfold jointOverlap
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [hR,hS]; ring

theorem sum_min_le_min_sum {W:Type*} [Fintype W] (R S:W→ℝ) :
    (∑ y,min (R y) (S y))≤min (∑ y,R y) (∑ y,S y) :=
  le_min (sum_le_sum fun _ _=>min_le_left _ _) (sum_le_sum fun _ _=>min_le_right _ _)

def nonzeroProb (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (x y:I→V) (g:space hB.eigenvalues) : ℝ :=
    ∏ i,positionLaw B hB (x i) g (y i)

def wordWeight (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:I→V) : ℝ :=
    ∏ i,weight B hB (x i)

theorem wordWeight_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:I→V) :
    0≤wordWeight B hB x := prod_nonneg fun _ _=>weight_nonneg _ _ _

theorem wordWeight_le_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:I→V) :
    wordWeight B hB x≤1  := prod_le_one₀ (fun _ _=>weight_nonneg _ _ _) (fun _ _=>weight_le_one _ _ _)

theorem position_mass_weight (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (g:space hB.eigenvalues) :
    ∑ y,positionLaw B hB x g y=weight B hB x := by
  have hh:=congrArg Complex.re (FractalNormalization.canonical_row_mass B hB g x)
  rw [←Complex.ofReal_sum,Complex.ofReal_re] at hh
  exact hh

theorem nonzeroProb_mass (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:I→V) (g:space hB.eigenvalues) :
    ∑ y,nonzeroProb B hB x y g=wordWeight B hB x := by
  unfold nonzeroProb wordWeight
  rw [←Fintype.prod_sum]
  -- normalize each slot independently
  simp_rw [position_mass_weight]

theorem nonzeroProb_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:I→V)
    (g:space hB.eigenvalues) : 0≤nonzeroProb B hB x y g :=
  prod_nonneg fun _ _=>positionLaw_nonneg _ _ _ _ _

theorem nonzeroProb_le_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:I→V)
    (g:space hB.eigenvalues) : nonzeroProb B hB x y g≤1 := by
  have hh:=Finset.single_le_sum (f:=fun z=>nonzeroProb B hB x z g)
     (fun z _=>nonzeroProb_nonneg B hB x z g) (mem_univ y)
  rw [nonzeroProb_mass] at hh
  exact hh.trans (wordWeight_le_one B hB x)

theorem nonzeroProb_integrable (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:I→V) :
    Integrable (nonzeroProb B hB x y) (μ hB.eigenvalues) := by
  refine Integrable.of_bound ?_ 1 ?_
  · have h (s:Finset I) : Measurable (fun g:space hB.eigenvalues=>∏ i∈s,positionLaw B hB (x i) g (y i)) := by
      induction s using Finset.induction_on with
      | empty => simpa using (measurable_const : Measurable (fun _:space hB.eigenvalues=>(1:ℝ)))
      | insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact (positionLaw_measurable B hB (x i) (y i)).mul ih
    exact (h univ).aestronglyMeasurable
  · exact Eventually.of_forall fun g=>by
      rw [Real.norm_of_nonneg (nonzeroProb_nonneg _ _ _ _ _)]
      exact nonzeroProb_le_one _ _ _ _ _

theorem row_nonzero_form (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:I→V) :
    row B hB x y =
      Complex.normSq ((if x=y then 1 else 0) -
        ∏ i,qEntry hB.eigenvalues (specBasis B hB) (x i) (y i)) +
      ∫ g,nonzeroProb B hB x y g ∂μ hB.eigenvalues := by
  unfold row nonzeroProb positionLaw
  simp_rw [map_prod]

theorem wordWeight_split (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:I→V) (z:J→V) :
    wordWeight B hB (Sum.elim x z)=wordWeight B hB x*wordWeight B hB z := by
  simp [wordWeight,Fintype.prod_sum_type]

theorem nonzeroProb_split (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (x y:I→V) (z w:J→V) (g:space hB.eigenvalues) :
    nonzeroProb B hB (Sum.elim x z) (Sum.elim y w) g =
      nonzeroProb B hB x y g*nonzeroProb B hB z w g := by
  simp [nonzeroProb,Fintype.prod_sum_type]

theorem return_lower_word (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:I→V) :
    (1-wordWeight B hB x)^2≤row B hB x x := by
  rw [row_nonzero_form]
  rw [if_pos rfl]
  simp_rw [←weight_cast B hB]
  rw [←Complex.ofReal_prod,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.normSq_ofReal,pow_two]
  exact le_add_of_nonneg_right (integral_nonneg fun g=>nonzeroProb_nonneg _ _ _ _ g)

theorem left_marginal_invisible_away (B:Matrix V V ℂ) (hB:B.IsHermitian) (a:V)
    (ha:invisible B hB a) (z:J→V) (y:I→V) (hy:y≠fun _=>a) :
    (∑ w:J→V,row B hB (Sum.elim (fun _:I=>a) z) (Sum.elim y w)) =
      wordWeight B hB z * row B hB (fun _:I=>a) y := by
  have hq : (∏ i:I,qEntry hB.eigenvalues (specBasis B hB) a (y i))=0 := by
    have h:=zero_word_invisible B hB a ha y
    rw [if_neg (Ne.symm hy),zero_sub,neg_eq_zero] at h
    exact h
  have hform (w:J→V) : row B hB (Sum.elim (fun _:I=>a) z) (Sum.elim y w) =
       ∫ g,nonzeroProb B hB (fun _:I=>a) y g*nonzeroProb B hB z w g ∂μ hB.eigenvalues := by
    rw [row_nonzero_form,Fintype.prod_sum_type]
    have hne : Sum.elim (fun _:I=>a) z ≠ Sum.elim y w := by
      intro h
      apply hy
      funext i
      exact (congrFun h (Sum.inl i)).symm
    simp only [if_neg hne,Sum.elim_inl,Sum.elim_inr,hq,zero_mul,sub_zero,Complex.normSq_zero,zero_add,nonzeroProb_split]
  simp_rw [hform]
  rw [←integral_finsetSum]
  · simp_rw [←Finset.mul_sum,nonzeroProb_mass,mul_comm (nonzeroProb B hB (fun _:I=>a) y _)]
    rw [integral_const_mul]
    congr 1
    rw [row_nonzero_form,zero_word_invisible B hB a ha,Complex.normSq_zero,zero_add]
  · intro w hw
    have h:=nonzeroProb_integrable B hB (Sum.elim (fun _:I=>a) z) (Sum.elim y w)
    have he : nonzeroProb B hB (Sum.elim (fun _:I=>a) z) (Sum.elim y w)=
        fun g=>nonzeroProb B hB (fun _:I=>a) y g*nonzeroProb B hB z w g :=
      funext (nonzeroProb_split B hB (fun _:I=>a) y z w)
    exact he ▸ h

theorem prob_split (u:V→ℝ) (y:I→V) (w:J→V) :
    prob u (Sum.elim y w)=prob u y*prob u w := by simp [prob,Fintype.prod_sum_type]

theorem prob_sum_one (u:V→ℝ) (hu:∑ v,u v=1) :
    ∑ y:I→V,prob u y=1 := by simpa [FractalEmpirical.expect] using expect_one (K:=I) u hu

theorem left_reference_marginal (u:V→ℝ) (hu:∑ v,u v=1) (y:I→V) :
    ∑ w:J→V,prob u (Sum.elim y w)=prob u y := by
  simp_rw [prob_split,←Finset.mul_sum,prob_sum_one u hu,mul_one]

/-- The invisible block bounds the overlap uniformly over all other slots.
The only exceptional marginal output is the repeated initial word itself. -/
theorem invisible_block_overlap (B:Matrix V V ℂ) (hB:B.IsHermitian) (a:V)
    (ha:invisible B hB a) (z:J→V) (u:V→ℝ) (hu:∀ v,0≤u v) (hu1:∑ v,u v=1) :
    jointOverlap (row B hB (Sum.elim (fun _:I=>a) z)) (prob u) ≤
      jointOverlap (row B hB (fun _:I=>a)) (prob u)+u a^Fintype.card I := by
  let R: (I⊕J→V)→ℝ := row B hB (Sum.elim (fun _:I=>a) z)
  let S: (I⊕J→V)→ℝ := prob u
  have hsplit : jointOverlap R S = ∑ y:I→V,∑ w:J→V,
      min (R (Sum.elim y w)) (S (Sum.elim y w)) := by
    unfold jointOverlap
    rw [←(Equiv.sumArrowEquivProdArrow I J V).symm.sum_comp (fun v=>min (R v) (S v)),
        Fintype.sum_prod_type]
    rfl
  rw [hsplit]
  have hterm (y:I→V) :
      (∑ w:J→V,min (R (Sum.elim y w)) (S (Sum.elim y w))) ≤
        min (row B hB (fun _:I=>a) y) (prob u y)+
          if y=(fun _:I=>a) then prob u y else 0 := by
    apply (sum_min_le_min_sum _ _).trans
    unfold R S
    rw [left_reference_marginal u hu1]
    by_cases hy:y=fun _:I=>a
    · rw [if_pos hy]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left
        (le_min (row_nonneg _ _ _ _) (prob_nonneg u hu _)))
    · rw [if_neg hy,add_zero,left_marginal_invisible_away B hB a ha z y hy]
      exact min_le_min (mul_le_of_le_one_left (row_nonneg _ _ _ _) (wordWeight_le_one _ _ _)) le_rfl
  calc
    _ ≤ ∑ y:I→V, (min (row B hB (fun _:I=>a) y) (prob u y)+
      if y=(fun _:I=>a) then prob u y else 0) := sum_le_sum fun y _=>hterm y
    _ = _ := by simp [jointOverlap,Finset.sum_add_distrib,prob]

/-- A visible-zero block gives a return-atom lower bound, no assumptions
on the remaining slots. -/
theorem visible_block_tv (B:Matrix V V ℂ) (hB:B.IsHermitian) (a:V)
    (z:J→V) (u:V→ℝ) (hu:∀ v,0≤u v) (hu1:∑ v,u v=1) :
    (1-weight B hB a^Fintype.card I)^2-u a^Fintype.card I≤
      totalVariation (row B hB (Sum.elim (fun _:I=>a) z)) (prob u) := by
  let x:I⊕J→V:=Sum.elim (fun _:I=>a) z
  have hlo:=return_lower_word B hB x
  have hw:wordWeight B hB x≤weight B hB a^Fintype.card I := by
    change wordWeight B hB (Sum.elim (fun _:I=>a) z)≤_
    rw [wordWeight_split]
    exact (mul_le_of_le_one_right (wordWeight_nonneg _ _ _) (wordWeight_le_one _ _ _)).trans
      (by simp [wordWeight])
  have ha:weight B hB a^Fintype.card I≤1:=pow_le_one₀ (weight_nonneg _ _ _) (weight_le_one _ _ _)
  have hs : (1-weight B hB a^Fintype.card I)^2≤(1-wordWeight B hB x)^2 := by
    nlinarith [wordWeight_nonneg B hB x]
  have hp:prob u x≤u a^Fintype.card I := by
    change prob u (Sum.elim (fun _:I=>a) z)≤_
    rw [prob_split]
    exact (mul_le_of_le_one_right (prob_nonneg u hu _) (FractalMixture.prob_le_one u hu hu1 _)).trans
      (by simp [prob])
  have ht:row B hB x x-prob u x≤totalVariation (row B hB x) (prob u) :=
    (point_tv_row_bounds B hB x x u hu hu1).1
  linarith

#print axioms overlap_eq_one_sub_tv
#print axioms sum_min_le_min_sum
#print axioms wordWeight_nonneg
#print axioms wordWeight_le_one
#print axioms position_mass_weight
#print axioms nonzeroProb_mass
#print axioms nonzeroProb_nonneg
#print axioms nonzeroProb_le_one
#print axioms nonzeroProb_integrable
#print axioms row_nonzero_form
#print axioms wordWeight_split
#print axioms nonzeroProb_split
#print axioms return_lower_word
#print axioms left_marginal_invisible_away
#print axioms prob_split
#print axioms prob_sum_one
#print axioms left_reference_marginal
#print axioms invisible_block_overlap
#print axioms visible_block_tv
end FractalMarginal
