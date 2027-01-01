import FractalLatentExponent
import FractalSymbolicHausdorffUpper
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.StrongLaw

/-! Independent reference Bernoulli law for a C4 latent distribution.
Kolmogorov extension and Etemadi's strong law are Mathlib theorems. -/
noncomputable section
open Classical Finset Filter Function MeasureTheory Set ProbabilityTheory FractalCylinder FractalSwitch
open scoped Topology ENNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 900000
namespace FractalLatent

def atomLaw (p:Fin 4→ℝ) : Measure (Fin 4) :=
    Measure.sum (fun a=>ENNReal.ofReal (p a) • Measure.dirac a)

lemma atomLaw_apply (p:Fin 4→ℝ) (s:Set (Fin 4)):
    atomLaw p s=∑ a,if a∈s then ENNReal.ofReal (p a) else 0 := by
  have hs:MeasurableSet s:=Set.toFinite s |>.measurableSet
  rw [atomLaw,Measure.sum_apply _ hs,tsum_fintype]
  apply sum_congr rfl
  intro a _
  rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hs]
  by_cases h:a∈s <;> simp [Set.indicator_apply,h]

lemma atomLaw_singleton (p:Fin 4→ℝ) (a:Fin 4):
    atomLaw p {a}=ENNReal.ofReal (p a) := by rw [atomLaw_apply]; simp

lemma atomLaw_prob (p:Fin 4→ℝ) (hp:∀ a,0≤p a) (hs:∑ a,p a=1):
    IsProbabilityMeasure (atomLaw p) := by
  constructor
  rw [atomLaw_apply]
  simp only [mem_univ,ite_true,←ENNReal.ofReal_sum_of_nonneg (fun a _=>hp a),hs,ENNReal.ofReal_one]

section Bernoulli
variable (p:Fin 4→ℝ) [IsProbabilityMeasure (atomLaw p)]

def iidFamily (I:Finset ℕ): Measure (I→Fin 4) :=
    Measure.pi fun _=>atomLaw p

-- Mathlib's ProductMeasure.isProjectiveMeasureFamily_pi argument, specialized here
-- to avoid importing the unrelated infinite-product kernel hierarchy.
instance iidFamily_probability (I:Finset ℕ) : IsProbabilityMeasure (iidFamily p I) := by
  unfold iidFamily
  infer_instance

lemma iidFamily_projective: IsProjectiveMeasureFamily (α:=fun _:ℕ=>Fin 4) (iidFamily p) := by
  intro I J hJI
  unfold iidFamily
  refine Measure.pi_eq (fun s ms=>?_ )
  have hmeas : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi ms
  have hm:Measurable (Finset.restrict₂ (π:=fun _:ℕ=>Fin 4) hJI) :=
    Measurable.of_eval (fun _=>measurable_pi_apply _)
  rw [Measure.map_apply hm hmeas, Finset.restrict₂_preimage hJI,Measure.pi_pi,prod_eq_prod_extend]

  rw [prod_eq_prod_extend]
  refine (prod_subset_one_on_sdiff hJI (fun x hx=>?_) (fun x hx=>?_)).symm
  · rw [Function.extend_val_apply (mem_sdiff.1 hx).1, dite_eq_right (mem_sdiff.1 hx).2, measure_univ]
  · rw [Function.extend_val_apply hx, Function.extend_val_apply (hJI hx), dite_eq_left hx]

def iidLaw: Measure Words :=
  projectiveLimit (iidFamily p) (iidFamily_projective p)

lemma iid_projective : IsProjectiveLimit (α:=fun _:ℕ=>Fin 4) (iidLaw p) (iidFamily p) :=
  isProjectiveLimit_projectiveLimit (iidFamily_projective p)

instance iidLaw_probability : IsProbabilityMeasure (iidLaw p) := (iid_projective p).isProbabilityMeasure

lemma iid_event (I:Finset ℕ) (t:ℕ→Set (Fin 4)):
    iidLaw p {x:Words|∀ i∈I,x i∈t i}=∏ i∈I,atomLaw p (t i) := by
  let T:Set (I→Fin 4):=Set.pi Set.univ (fun i=>t i.1)
  have hT:MeasurableSet T := MeasurableSet.univ_pi fun i=>Set.toFinite _ |>.measurableSet
  have he:{x:Words|∀ i∈I,x i∈t i}=MeasureTheory.cylinder I T := by
    ext x
    simp [MeasureTheory.cylinder,T,Set.mem_pi,Finset.restrict]
  rw [he,(iid_projective p).measure_cylinder _ hT]
  unfold iidFamily T
  rw [Measure.pi_pi]
  exact Finset.prod_attach I fun i=>atomLaw p (t i)

lemma iid_coord (i:ℕ) (S:Set (Fin 4)):
    iidLaw p ((fun x:Words=>x i) ⁻¹' S)=atomLaw p S := by
  have h:=iid_event p {i} (fun _=>S)
  simpa [Set.preimage] using h

lemma iid_coords_indep {i j:ℕ} (hij:i≠j):
    (fun x:Words=>x i) ⟂ᵢ[iidLaw p] (fun x:Words=>x j) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  let t:ℕ→Set (Fin 4):=fun k=>if k=i then S else T
  have he:((fun x:Words=>x i) ⁻¹' S ∩ (fun x:Words=>x j) ⁻¹' T)=
      {x:Words|∀ k∈({i,j}:Finset ℕ),x k∈t k}:=by
    ext x
    simp [t,hij,Ne.symm hij]
  rw [he,iid_event,prod_pair hij,iid_coord,iid_coord]
  simp [t,Ne.symm hij]

lemma iid_coord_map (i:ℕ) : Measure.map (fun x:Words=>x i) (iidLaw p)=atomLaw p := by
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS,iid_coord]

lemma iid_coord_ident (i:ℕ) : IdentDistrib (fun x:Words=>x i) (fun x:Words=>x 0) (iidLaw p) (iidLaw p) :=
  ⟨(measurable_pi_apply i).aemeasurable,(measurable_pi_apply 0).aemeasurable,(iid_coord_map p i).trans (iid_coord_map p 0).symm⟩

lemma iid_prefix_mass (n:ℕ) (w:Word n):
    iidLaw p (wordCyl w)=∏ i:Fin n,ENNReal.ofReal (p (w i)) := by
  let t:ℕ→Set (Fin 4):=fun i=>if h:i<n then {w ⟨i,h⟩} else Set.univ
  have he:wordCyl w={x:Words|∀ i∈Finset.range n,x i∈t i} := by
    ext x
    constructor
    · intro hx i hi
      have hi':i<n:=mem_range.mp hi
      have hw:=congrFun hx ⟨i,hi'⟩
      simpa [t,hi',wordPrefix] using hw
    · intro hx
      show wordPrefix n x=w
      funext i
      have h:=hx i.1 (mem_range.mpr i.2)
      simpa [t,i.2,wordPrefix] using h
  rw [he,iid_event]
  rw [←Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  simp [t,i.2,atomLaw_singleton]

def indicatorSymbol (a:Fin 4) (x:Fin 4):ℝ := if x=a then 1 else 0
lemma indicatorSymbol_measurable (a:Fin 4):Measurable (indicatorSymbol a) := measurable_of_countable _
lemma indicatorSymbol_integrable (a:Fin 4):Integrable (indicatorSymbol a) (atomLaw p) :=
  Integrable.of_bound (indicatorSymbol_measurable a).aestronglyMeasurable 1
    (Eventually.of_forall fun x=>by by_cases h:x=a <;> simp [indicatorSymbol,h])

lemma indicatorSymbol_integral (a:Fin 4) (hp:∀ i,0≤p i):
    (∫ x,indicatorSymbol a x ∂atomLaw p)=p a := by
  have h:indicatorSymbol a = Set.indicator {a} (fun _=> (1:ℝ)):=by
    funext x
    by_cases he:x=a <;> simp [indicatorSymbol,he]
  rw [h,integral_indicator (measurableSet_singleton _),integral_const,Measure.real_def,Measure.restrict_apply_univ,
    atomLaw_singleton,ENNReal.toReal_ofReal (hp a)]
  simp

lemma iid_freq_ae (a:Fin 4) (hp:∀ i,0≤p i):
    ∀ᵐ x ∂iidLaw p,Tendsto (fun n:ℕ=>freq (wordPrefix n x) a) atTop (𝓝 (p a)) := by
  let X:ℕ→Words→ℝ:=fun i x=>indicatorSymbol a (x i)
  have hint:Integrable (X 0) (iidLaw p) := by
    have hh:=indicatorSymbol_integrable p a
    rw [←iid_coord_map p 0] at hh
    exact hh.comp_measurable (measurable_pi_apply 0)
  have hIndep:Pairwise ((· ⟂ᵢ[iidLaw p] ·) on X):=by
    intro i j hij
    exact (iid_coords_indep p hij).comp (indicatorSymbol_measurable a) (indicatorSymbol_measurable a)
  have hid:∀ i,IdentDistrib (X i) (X 0) (iidLaw p) (iidLaw p):=
    fun i=>(iid_coord_ident p i).comp (indicatorSymbol_measurable a)
  have hI:(∫ x,X 0 x ∂iidLaw p)=p a := by
    change (∫ x,indicatorSymbol a (x 0) ∂iidLaw p)=p a
    rw [←integral_map (measurable_pi_apply 0).aemeasurable (indicatorSymbol_measurable a).aestronglyMeasurable,
      iid_coord_map,indicatorSymbol_integral p a hp]
  have h:=strong_law_ae_real X hint hIndep hid
  rw [hI] at h
  filter_upwards [h] with x hx
  refine hx.congr' (Eventually.of_forall fun n=>?_)
  unfold freq FractalTypes.histogram
  simp only [indicatorSymbol]
  rw [←Fin.sum_univ_eq_sum_range]
  congr 1
  simp only [X,indicatorSymbol,wordPrefix,Finset.sum_boole]
  congr 2

lemma iid_supported_ae (hp:∀ i,0≤p i):
    ∀ᵐ x ∂iidLaw p,∀ i,0<p (x i) := by
  rw [ae_all_iff]
  intro i
  have h:∀ a:Fin 4,p a=0→iidLaw p {x:Words|x i=a}=0:=by
    intro a ha
    have h:=iid_coord p i {a}
    simpa [ha,atomLaw_singleton,Set.preimage] using h
  have hh:∀ a:Fin 4,∀ᵐ x ∂iidLaw p,p a=0→x i≠a := by
    intro a
    by_cases he:p a=0
    · exact (ae_iff.mpr (by simpa [he] using h a he))
    · simp [he]
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact lt_of_le_of_ne (hp _) (fun he=>hx (x i) he.symm rfl)

end Bernoulli
#print axioms iid_prefix_mass
#print axioms iid_freq_ae
#print axioms iid_supported_ae
end FractalLatent
