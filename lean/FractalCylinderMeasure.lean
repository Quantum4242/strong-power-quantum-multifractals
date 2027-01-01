import FractalCylinderLimit
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! The actual strong-power probability cylinder values define a
unique probability measure on infinite symbolic words. Uses Mathlib's
Kolmogorov extension theorem, with the projective family certified
from the physical marginal theorem. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set FractalSwitch FractalRowLimit FractalAllStarts
open scoped ENNReal Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
namespace FractalCylinder

def finiteLaw {W:Type*} [Fintype W] [MeasurableSpace W] (p:W→ℝ) : Measure W :=
  Measure.sum fun w=>ENNReal.ofReal (p w) • Measure.dirac w

lemma finiteLaw_apply {W:Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (p:W→ℝ) (s:Set W) (hs:MeasurableSet s) :
    finiteLaw p s=∑ w,if w∈s then ENNReal.ofReal (p w) else 0 := by
  rw [finiteLaw,Measure.sum_apply _ hs,tsum_fintype]
  apply sum_congr rfl
  intro w _
  rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hs]
  by_cases h:w∈s <;> simp [Set.indicator_apply,h]

lemma finiteLaw_singleton {W:Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (p:W→ℝ) (w:W) : finiteLaw p {w}=ENNReal.ofReal (p w) := by
  rw [finiteLaw_apply _ _ (measurableSet_singleton _)]
  simp

lemma finiteLaw_probability {W:Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (p:W→ℝ) (hp:∀ w,0≤p w) (hs:∑ w,p w=1) : IsProbabilityMeasure (finiteLaw p) := by
  constructor
  rw [finiteLaw_apply _ _ MeasurableSet.univ]
  simp only [mem_univ,ite_true,←ENNReal.ofReal_sum_of_nonneg (fun w _=>hp w),hs,ENNReal.ofReal_one]

/-- A subset of a finite index set has an exact C4 readout marginal,
irrespective of its index order. -/
lemma arbitrary_index_marginal {I:Type*} [Fintype I] (S:I→Prop) [DecidablePred S] (a:Fin 4)
    (y:{i // S i}→Fin 4) :
    (∑ w:I→Fin 4, if (fun i:{i // S i}=>w i.1)=y then P (fun _=>a) w else 0)=
      P (fun _=>a) y := by
  let e : {i // S i}⊕{i // ¬S i} ≃ I := Equiv.sumCompl S
  let f : (({i // S i}→Fin 4)×({i // ¬S i}→Fin 4)) ≃ (I→Fin 4) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (e.arrowCongr (Equiv.refl _))
  have hf (u:{i // S i}→Fin 4) (v:{i // ¬S i}→Fin 4) :
      f (u,v) = Sum.elim u v∘e.symm := by
    funext i
    change (Equiv.sumArrowEquivProdArrow _ _ _).symm (u,v) (e.symm i) = Sum.elim u v (e.symm i)
    rfl
  rw [←f.sum_comp (fun w:I→Fin 4=>if (fun i:{i // S i}=>w i.1)=y then P (fun _=>a) w else 0),
    Fintype.sum_prod_type]
  have hrestr (u:{i // S i}→Fin 4) (v:{i // ¬S i}→Fin 4) :
      (fun i:{i // S i}=>f (u,v) i.1)=u := by
    funext i
    rw [hf]
    change Sum.elim u v (e.symm i.1)=u i
    rw [Equiv.sumCompl_symm_apply_of_pos i.2]
    rfl
  have hrow (u:{i // S i}→Fin 4) (v:{i // ¬S i}→Fin 4) :
      P (fun _:I=>a) (f (u,v))=P (Sum.elim (fun _=>a) (fun _=>a)) (Sum.elim u v) := by
    rw [hf]
    have hh:=row_reindex base base_herm e.symm (Sum.elim (fun _=>a) (fun _=>a)) (Sum.elim u v)
    have hconst : Sum.elim (fun _:{i // S i}=>a) (fun _:{i // ¬S i}=>a) ∘ e.symm = fun _=>a := by
      funext w
      change Sum.elim (fun _:{i // S i}=>a) (fun _:{i // ¬ S i}=>a) (e.symm w)=a
      cases e.symm w <;> rfl
    rw [hconst] at hh
    exact hh
  simp_rw [hrestr,hrow]
  rw [sum_eq_single y]
  · simp only [ite_true]
    have h:=actual_C4_left_marginal (J:={i:I // ¬S i}) (fun _=>a) y (fun _=>a)
    have heq: (@Pi.instFintype {i:I // ¬S i} (fun _=>Fin 4)
      (fun a b=>Classical.propDecidable (a=b)) (Subtype.fintype _) (fun _=>Fin.fintype 4)) =
      (@Pi.instFintype {i:I // ¬S i} (fun _=>Fin 4) (fun a b=>Subtype.instDecidableEq a b) (Subtype.fintype _) (fun _=>Fin.fintype 4)) :=
        Subsingleton.elim _ _
    rw [heq] at h
    exact h
  · intro u _ hu
    simp [hu]
  · simp

def physicalFamily (a:Fin 4) (I:Finset ℕ) : Measure (I→Fin 4) :=
  finiteLaw (P (fun _:I=>a))

instance physicalFamily_probability (a:Fin 4) (I:Finset ℕ) :
    IsProbabilityMeasure (physicalFamily a I) := by
  unfold physicalFamily
  apply finiteLaw_probability
  · intro w
    exact P_nonneg' _ w
  · have h:=P_sum (K:=↥I) (fun _=>a)
    have heq: (@Pi.instFintype (↥I) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Finset.Subtype.fintype I) (fun _=>Fin.fintype 4)) =
      (@Pi.instFintype (↥I) (fun _=>Fin 4) (fun a b=>Subtype.instDecidableEq a b) (Finset.Subtype.fintype I) (fun _=>Fin.fintype 4)) :=
        Subsingleton.elim _ _
    rw [heq] at h
    exact h

theorem physicalFamily_projective (a:Fin 4) : IsProjectiveMeasureFamily (α:=fun _:ℕ=>Fin 4) (physicalFamily a) := by
  intro I J hJI
  apply Measure.ext_of_singleton
  intro y
  have hm : Measurable (Finset.restrict₂ (π:=fun _:ℕ=>Fin 4) hJI) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  rw [physicalFamily,physicalFamily,finiteLaw_singleton,Measure.map_apply hm (measurableSet_singleton _),
    finiteLaw_apply _ _ ((measurableSet_singleton _).preimage hm)]
  let S : I→Prop:=fun i=>i.val∈J
  let e : {i:I // S i} ≃ J :=
    ⟨fun i=>⟨i.1.val,i.2⟩,fun j=>⟨⟨j.val,hJI j.2⟩,j.2⟩,fun i=>by cases i;rfl,fun j=>by cases j;rfl⟩
  have hr (w:I→Fin 4) : Finset.restrict₂ (π:=fun _:ℕ=>Fin 4) hJI w=y ↔ (fun i:{i:I // S i}=>w i.1)=y∘e := by
    constructor
    · intro h; funext i; exact congrFun h (e i)
    · intro h; funext j; exact congrFun h (e.symm j)
  simp only [Set.mem_preimage,Set.mem_singleton_iff,hr]
  have hh (w:I→Fin 4) :
      (if (fun i:{i:I // S i}=>w i.1)=y∘e then ENNReal.ofReal (P (fun _=>a) w) else 0)=
      ENNReal.ofReal (if (fun i:{i:I // S i}=>w i.1)=y∘e then P (fun _=>a) w else 0) := by split <;> simp
  simp_rw [hh]
  have hnn (w:I→Fin 4) (_:w∈(Finset.univ:Finset (I→Fin 4))) :
      0≤(if (fun i:{i:I // S i}=>w i.1)=y∘e then P (fun _=>a) w else 0) := by
    split <;> first | exact P_nonneg' _ _ | exact le_rfl
  rw [←ENNReal.ofReal_sum_of_nonneg hnn]
  have h := arbitrary_index_marginal S a (y∘e)
  have heq: (@Pi.instFintype (↥I) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Finset.Subtype.fintype I) (fun _=>Fin.fintype 4)) =
      (@Pi.instFintype (↥I) (fun _=>Fin 4) (fun a b=>Subtype.instDecidableEq a b) (Finset.Subtype.fintype I) (fun _=>Fin.fintype 4)) :=
        Subsingleton.elim _ _
  rw [heq] at h
  rw [h]
  congr 1
  exact (row_reindex base base_herm e (fun _=>a) y).symm

def infinitePhysical (a:Fin 4) : Measure (ℕ→Fin 4) :=
    projectiveLimit (physicalFamily a) (physicalFamily_projective a)

theorem infinitePhysical_projective (a:Fin 4) :
    IsProjectiveLimit (α:=fun _:ℕ=>Fin 4) (infinitePhysical a) (physicalFamily a) :=
  isProjectiveLimit_projectiveLimit (physicalFamily_projective a)

instance infinitePhysical_probability (a:Fin 4) : IsProbabilityMeasure (infinitePhysical a) :=
  (infinitePhysical_projective a).isProbabilityMeasure

theorem infinite_cylinder_mass (a:Fin 4) (I:Finset ℕ) (y:I→Fin 4) :
    infinitePhysical a (MeasureTheory.cylinder I {y})=ENNReal.ofReal (P (fun _=>a) y) := by
  rw [(infinitePhysical_projective a).measure_cylinder _ (measurableSet_singleton _)]
  exact finiteLaw_singleton _ _

theorem infinitePhysical_unique (a:Fin 4) (ν:Measure (ℕ→Fin 4))
    (h:IsProjectiveLimit (α:=fun _:ℕ=>Fin 4) ν (physicalFamily a)) : ν=infinitePhysical a :=
  h.unique (infinitePhysical_projective a)

#print axioms arbitrary_index_marginal
#print axioms physicalFamily_projective
#print axioms infinitePhysical_projective
#print axioms infinite_cylinder_mass
#print axioms infinitePhysical_unique
end FractalCylinder
