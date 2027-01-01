import FractalBridge
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Subgroup

/-! Construct one compact finite-dimensional phase space for *all*
strong-power depths, by imposing exact spectral product relations.
The zero sector has a separate auxiliary character. -/
noncomputable section
open Finset Classical MeasureTheory
open scoped BigOperators Topology ComplexConjugate
namespace FractalHaar
variable {V:Type*} [Fintype V] [DecidableEq V]

def eprod (lam:V→ℝ) {n:ℕ} (a:Fin n→V) : ℝ := ∏ i,lam (a i)
def zprod (z:V→Circle) {n:ℕ} (a:Fin n→V) : Circle := ∏ i,z (a i)

def phaseTorus (lam:V→ℝ) : Subgroup (V→Circle) where
  carrier := {z | ∀ (n:ℕ) (a b:Fin n→V),
    eprod lam a≠0 → eprod lam a=eprod lam b → zprod z a=zprod z b}
  one_mem' := by intro n a b ha hab; simp [zprod]
  mul_mem' := by
    intro z w hz hw n a b ha hab
    unfold zprod
    simp only [Pi.mul_apply,Finset.prod_mul_distrib]
    change zprod z a*zprod w a=zprod z b*zprod w b
    rw [hz n a b ha hab,hw n a b ha hab]
  inv_mem' := by
    intro z hz n a b ha hab
    unfold zprod
    simp only [Pi.inv_apply,Finset.prod_inv_distrib]
    change (zprod z a)⁻¹=(zprod z b)⁻¹
    rw [hz n a b ha hab]

theorem continuous_zprod {n:ℕ} (a:Fin n→V) : Continuous (fun z:V→Circle => zprod z a) := by
  unfold zprod
  exact continuous_finsetProd _ (fun i _ => continuous_apply (a i))

theorem phaseTorus_closed (lam:V→ℝ) : IsClosed (phaseTorus lam : Set (V→Circle)) := by
  have h : (phaseTorus lam : Set (V→Circle)) =
      ⋂ (n:ℕ), ⋂ (a:Fin n→V), ⋂ (b:Fin n→V), ⋂ (_:eprod lam a≠0),
        ⋂ (_:eprod lam a=eprod lam b), {z | zprod z a=zprod z b} := by
    ext z
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    rfl
  rw [h]
  repeat' apply isClosed_iInter; intro
  exact isClosed_eq (continuous_zprod _) (continuous_zprod _)

instance torus_compact (lam:V→ℝ) : CompactSpace (phaseTorus lam) :=
    isCompact_iff_compactSpace.mp ((phaseTorus_closed lam).isCompact)

def space (lam:V→ℝ) := Circle × phaseTorus lam
instance (lam:V→ℝ) : CommGroup (space lam) := inferInstanceAs (CommGroup (Circle × phaseTorus lam))
instance (lam:V→ℝ) : TopologicalSpace (space lam) := inferInstanceAs (TopologicalSpace (Circle × phaseTorus lam))
instance (lam:V→ℝ) : T2Space (space lam) := inferInstanceAs (T2Space (Circle × phaseTorus lam))
instance (lam:V→ℝ) : CompactSpace (space lam) := inferInstanceAs (CompactSpace (Circle × phaseTorus lam))
instance (lam:V→ℝ) : SecondCountableTopology (space lam) :=
  inferInstanceAs (SecondCountableTopology (Circle × phaseTorus lam))
instance (lam:V→ℝ) : IsTopologicalGroup (space lam) :=
  inferInstanceAs (IsTopologicalGroup (Circle × phaseTorus lam))
instance (lam:V→ℝ) : MeasurableSpace (space lam) := borel _
instance (lam:V→ℝ) : BorelSpace (space lam) := ⟨rfl⟩
instance (lam:V→ℝ) : MeasurableMul (space lam) := inferInstance

/-- Haar probability on the compact phase model; scale on the full group. -/
def μ (lam:V→ℝ) : Measure (space lam) :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ :
    TopologicalSpace.PositiveCompacts (space lam))

instance (lam:V→ℝ) : IsProbabilityMeasure (μ lam) :=
  ⟨by unfold μ; exact Measure.haarMeasure_self⟩
instance (lam:V→ℝ) : (μ lam).IsMulLeftInvariant := by unfold μ; infer_instance

theorem eprod_ne_zero {lam:V→ℝ} {n:ℕ} {a:Fin n→V} (h:eprod lam a≠0) (i:Fin n) :
    lam (a i)≠0 := by
  intro hi
  exact h (Finset.prod_eq_zero (mem_univ i) hi)

def magPhase (lam:V→ℝ) (t:ℝ) : V→Circle := fun v=>Circle.exp (t*Real.log (lam v))

theorem exp_prod_log {n:ℕ} (f:Fin n→ℝ) (h:∀ i,f i≠0) (t:ℝ) :
    (∏ i,Circle.exp (t*Real.log (f i))) = Circle.exp (t*Real.log (∏ i,f i)) := by
  rw [Real.log_prod (fun i _ => h i),Finset.mul_sum]
  have hh (s:Finset (Fin n)) : (∏ i∈s,Circle.exp (t*Real.log (f i))) =
      Circle.exp (∑ i∈s,t*Real.log (f i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,Circle.exp_add,ih]
  exact hh univ

theorem magPhase_rel (lam:V→ℝ) (t:ℝ) : magPhase lam t ∈ phaseTorus lam := by
  intro n a b ha hab
  unfold zprod magPhase
  rw [exp_prod_log _ (eprod_ne_zero ha),
      exp_prod_log _ (eprod_ne_zero (hab ▸ ha))]
  exact congrArg (fun x:ℝ => Circle.exp (t*Real.log x)) hab

/-- Real signs as circle characters. The zero value is never used in a
nonzero-product relation. -/
def signPhase (r:ℝ) : Circle := if r<0 then -1 else 1

theorem signPhase_mul (r s:ℝ) (hr:r≠0) (hs:s≠0) :
    signPhase (r*s)=signPhase r*signPhase s := by
  unfold signPhase
  rcases lt_or_gt_of_ne hr with hn|hp <;> rcases lt_or_gt_of_ne hs with hsn|hsp
  · have hh:=mul_pos_of_neg_of_neg hn hsn
    simp [hn,hsn,not_lt_of_gt hh]
  · simp [hn,not_lt_of_gt hsp,mul_neg_of_neg_of_pos hn hsp]
  · simp [not_lt_of_gt hp,hsn,mul_neg_of_pos_of_neg hp hsn]
  · simp [not_lt_of_gt hp,not_lt_of_gt hsp,not_lt_of_gt (mul_pos hp hsp)]

theorem signPhase_prod {I:Type*} (s:Finset I) (f:I→ℝ) (h:∀ i∈s,f i≠0) :
    signPhase (∏ i∈s,f i)=∏ i∈s,signPhase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num [signPhase]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,signPhase_mul]
    · rw [ih (fun j hj => h j (mem_insert_of_mem hj))]
    · exact h i (mem_insert_self _ _)
    · exact Finset.prod_ne_zero_iff.mpr (fun j hj => h j (mem_insert_of_mem hj))

theorem signPhase_rel (lam:V→ℝ) : (fun v=>signPhase (lam v))∈phaseTorus lam := by
  intro n a b ha hab
  unfold zprod
  rw [←signPhase_prod _ _ (fun i _ => eprod_ne_zero ha i),
      ←signPhase_prod _ _ (fun i _ => eprod_ne_zero (hab ▸ ha) i)]
  exact congrArg signPhase hab

theorem mag_separates (r s:ℝ) (hr:r≠0) (hs:s≠0) (h:|r|≠|s|) :
    ∃ t:ℝ, Circle.exp (t*Real.log r) ≠ Circle.exp (t*Real.log s) := by
  have hd : Real.log r-Real.log s≠0 := by
    intro hh
    have he := sub_eq_zero.mp hh
    rw [←Real.log_abs r,←Real.log_abs s] at he
    exact h (Real.log_injOn_pos (abs_pos.mpr hr) (abs_pos.mpr hs) he)
  refine ⟨Real.pi/(Real.log r-Real.log s),?_⟩
  intro he
  apply Circle.exp_pi_ne_one
  rw [show Real.pi=(Real.pi/(Real.log r-Real.log s))*Real.log r-
      (Real.pi/(Real.log r-Real.log s))*Real.log s by field_simp <;> ring,
    Circle.exp_sub,he,div_self']

theorem sign_separates (r s:ℝ) (hr:r≠0) (hs:s≠0) (h:|r|=|s|) (hne:r≠s) :
    signPhase r≠signPhase s := by
  rcases lt_or_gt_of_ne hr with hn|hp <;> rcases lt_or_gt_of_ne hs with hsn|hsp
  · rw [abs_of_neg hn,abs_of_neg hsn] at h
    exact False.elim (hne (neg_inj.mp h))
  · simp [signPhase,hn,not_lt_of_gt hsp,Circle.neg_ne_self]
  · simp only [signPhase,not_lt_of_gt hp,hsn,if_false,if_true]
    exact (Circle.neg_ne_self (1:Circle)).symm
  · rw [abs_of_pos hp,abs_of_pos hsp] at h
    exact False.elim (hne h)

/-- The auxiliary zero coordinate separates zero energy from any nonzero
energy; all nonzero words use only the common base phase torus. -/
def wordChar (lam:V→ℝ) {n:ℕ} (g:space lam) (a:Fin n→V) : Circle :=
    if eprod lam a=0 then g.1 else zprod g.2.1 a

theorem wordChar_mul (lam:V→ℝ) {n:ℕ} (g h:space lam) (a:Fin n→V) :
    wordChar lam (g*h) a=wordChar lam g a*wordChar lam h a := by
  by_cases hz:eprod lam a=0
  · simp only [wordChar,if_pos hz]
    rfl
  · simp only [wordChar,if_neg hz,zprod]
    change (∏ i,(g.2.1 (a i))*(h.2.1 (a i)))=(∏ i,g.2.1 (a i))*(∏ i,h.2.1 (a i))
    exact Finset.prod_mul_distrib

theorem wordChar_equal (lam:V→ℝ) {n:ℕ} (a b:Fin n→V)
    (he:eprod lam a=eprod lam b) (g:space lam) :
    wordChar lam g a=wordChar lam g b := by
  by_cases hz:eprod lam a=0
  · simp [wordChar,hz,←he]
  · simp only [wordChar,if_neg hz,if_neg (he ▸ hz)]
    exact g.2.2 n a b hz he

theorem wordChar_separate (lam:V→ℝ) {n:ℕ} (a b:Fin n→V)
    (he:eprod lam a≠eprod lam b) :
    ∃ g:space lam,wordChar lam g a≠wordChar lam g b := by
  by_cases ha:eprod lam a=0
  · have hb:eprod lam b≠0 := fun h => he (ha.trans h.symm)
    refine ⟨(-1,1),?_⟩
    simp [wordChar,ha,hb,zprod,Circle.neg_ne_self]
  · by_cases hb:eprod lam b=0
    · refine ⟨(-1,1),?_⟩
      simpa [wordChar,ha,hb,zprod] using (Circle.neg_ne_self (1:Circle)).symm
    · by_cases hab:|eprod lam a|=|eprod lam b|
      · refine ⟨(1,⟨fun v=>signPhase (lam v),signPhase_rel lam⟩),?_⟩
        simp only [wordChar,if_neg ha,if_neg hb,zprod]
        rw [←signPhase_prod _ _ (fun i _=>eprod_ne_zero ha i),
            ←signPhase_prod _ _ (fun i _=>eprod_ne_zero hb i)]
        exact sign_separates _ _ ha hb hab he
      · obtain ⟨t,ht⟩:=mag_separates _ _ ha hb hab
        refine ⟨(1,⟨magPhase lam t,magPhase_rel lam t⟩),?_⟩
        simp only [wordChar,if_neg ha,if_neg hb,zprod,magPhase]
        rw [exp_prod_log _ (eprod_ne_zero ha),exp_prod_log _ (eprod_ne_zero hb)]
        exact ht

theorem continuous_wordChar (lam:V→ℝ) {n:ℕ} (a:Fin n→V) :
    Continuous (fun g:space lam=>wordChar lam g a) := by
  by_cases h:eprod lam a=0
  · simp only [wordChar,if_pos h]
    exact continuous_fst
  · simp only [wordChar,if_neg h]
    exact (continuous_zprod a).comp (continuous_subtype_val.comp continuous_snd)

#print axioms phaseTorus_closed
#print axioms magPhase_rel
#print axioms signPhase_rel
#print axioms mag_separates
#print axioms sign_separates
#print axioms wordChar_mul
#print axioms wordChar_equal
#print axioms wordChar_separate
#print axioms continuous_wordChar
end FractalHaar
