import FractalFiniteInfoWeakMin

/-! Atomic probability laws of finite spectra. Taking products
of independent draws and mapping through the min/sum proxy preserves
the exact finite weights. -/
noncomputable section
open Classical Finset Set MeasureTheory Filter
open scoped Topology ENNReal
namespace FractalFiniteInfo
set_option maxHeartbeats 800000

variable {X Y A B C:Type*} [Fintype X] [Fintype Y]
variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

def atomMeasure (w:X→ℝ) (f:X→A) : Measure A :=
  Measure.sum (fun i=>ENNReal.ofReal (w i) • Measure.dirac (f i))

lemma atomMeasure_apply (w:X→ℝ) (f:X→A) (s:Set A) (hs:MeasurableSet s) :
    atomMeasure w f s=∑ i,if f i∈s then ENNReal.ofReal (w i) else 0 := by
  unfold atomMeasure
  rw [Measure.sum_apply _ hs,tsum_fintype]
  apply sum_congr rfl
  intro i _
  rw [Measure.smul_apply,Measure.dirac_apply' _ hs]
  by_cases h:f i∈s <;> simp [h]

lemma atomMeasure_real (w:X→ℝ) (f:X→A) (s:Set A) (hs:MeasurableSet s)
    (hw:∀ i,0≤w i) :
    (atomMeasure w f).real s=lawMass w (fun i=>f i∈s) := by
  rw [Measure.real,atomMeasure_apply _ _ _ hs,ENNReal.toReal_sum]
  · unfold lawMass
    apply sum_congr rfl
    intro i _
    by_cases h:f i∈s <;> simp [h,hw i]
  · intro i _
    by_cases h:f i∈s <;> simp [h]

lemma atomMeasure_probability (w:X→ℝ) (f:X→A)
    (hw:∀ i,0≤w i) (hs:∑ i,w i=1) :
    IsProbabilityMeasure (atomMeasure w f) where
  measure_univ:=by
    rw [atomMeasure_apply _ _ _ MeasurableSet.univ]
    simp only [mem_univ,if_true]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>hw i),hs,ENNReal.ofReal_one]

def specProb (w:X→ℝ) (f:X→A) (hw:∀ i,0≤w i) (hs:∑ i,w i=1) :
    ProbabilityMeasure A := ⟨atomMeasure w f,atomMeasure_probability w f hw hs⟩

lemma atomMeasure_map (w:X→ℝ) (f:X→A) (g:A→C) (hg:Measurable g) :
    (atomMeasure w f).map g=atomMeasure w (g∘f) := by
  ext s hs
  rw [Measure.map_apply hg hs,atomMeasure_apply _ _ _ (hs.preimage hg),atomMeasure_apply _ _ _ hs]
  rfl

lemma atomMeasure_prod (w:X→ℝ) (v:Y→ℝ) (f:X→A) (g:Y→B)
    (hw:∀ i,0≤w i) (hv:∀ j,0≤v j) :
    (atomMeasure w f).prod (atomMeasure v g) =
      atomMeasure (fun p:X×Y=>w p.1*v p.2) (fun p=>(f p.1,g p.2)) := by
  unfold atomMeasure
  rw [Measure.prod_sum]
  apply congrArg Measure.sum
  funext p
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.dirac_prod_dirac,smul_smul,
    ←ENNReal.ofReal_mul (hw _)]

lemma atomMeasure_min (w:X→ℝ) (f:X→ℝ) (hw:∀ i,0≤w i) (hs:∑ i,w i=1) :
    (minLaw (specProb w f hw hs):Measure ℝ) =
      atomMeasure (fun p:X×X=>w p.1*w p.2) (fun p=>min (f p.1) (f p.2)) := by
  unfold minLaw
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change ((atomMeasure w f).prod (atomMeasure w f)).map _ = _
  rw [atomMeasure_prod w w f f hw hw,atomMeasure_map _ _ _ (by fun_prop)]
  rfl

lemma atomMeasure_sumMin (w:X→ℝ) (v:Y→ℝ) (f:X→ℝ) (g:Y→ℝ)
    (hw:∀ i,0≤w i) (hv:∀ i,0≤v i) (hs:∑ i,w i=1) (ht:∑ i,v i=1) :
    (sumMinLaw (specProb w f hw hs) (specProb v g hv ht):Measure ℝ)=
      atomMeasure (fun p:GapQuad X Y=>(w p.1.1*w p.1.2)*(v p.2.1*v p.2.2))
        (fun p=>min (f p.1.1) (f p.1.2)+min (g p.2.1) (g p.2.2)) := by
  unfold sumMinLaw sumLaw
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
      atomMeasure_min _ _ _ _,atomMeasure_min _ _ _ _]
  rw [atomMeasure_prod _ _ _ _ (fun i=>mul_nonneg (hw _) (hw _))
    (fun i=>mul_nonneg (hv _) (hv _)), atomMeasure_map _ _ _ (by fun_prop)]
  rfl

lemma qMass_min_tail (a:X→ℂ) (b:Y→ℂ) (f:X→ℝ) (g:Y→ℝ) (z:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ i,Complex.normSq (b i)=1) :
    survival (sumMinLaw
      (specProb (fun i=>Complex.normSq (a i)) f (fun _=>Complex.normSq_nonneg _) ha)
      (specProb (fun i=>Complex.normSq (b i)) g (fun _=>Complex.normSq_nonneg _) hb)) z =
    lawMass (qMass a b) (fun p=>z≤min (f p.1.1) (f p.1.2)+min (g p.2.1) (g p.2.2)) := by
  unfold survival
  rw [atomMeasure_sumMin _ _ _ _ _ _ ha hb]
  change (atomMeasure (qMass a b) _).real (Ici z) = _
  rw [atomMeasure_real _ _ _ measurableSet_Ici (qMass_nonneg _ _)]
  rfl

#print axioms atomMeasure_probability
#print axioms atomMeasure_map
#print axioms atomMeasure_prod
#print axioms qMass_min_tail
end FractalFiniteInfo
