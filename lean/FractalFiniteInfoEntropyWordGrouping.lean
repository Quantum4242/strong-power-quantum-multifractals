import FractalFiniteInfoEntropyJointLimit
import FractalEnergyEntropy
import FractalFiniteInfoWordProfile

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalIIDMoments FractalEmpirical FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false

lemma atomMeasure_grouped {S L A:Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [MeasurableSpace A] (f:S→L) (a:S→ℂ) (X:L→A) :
    atomMeasure (fun i=>Complex.normSq (a i)) (X∘f)=
      atomMeasure (fun j=>Complex.normSq (groupedAmp f a j)) X := by
  ext u hu
  simp only [atomMeasure_apply _ _ _ hu,groupedAmp_mass,groupMass,Function.comp_apply]
  rw [←Finset.sum_fiberwise univ f (fun i=>if X (f i)∈u then ENNReal.ofReal (Complex.normSq (a i)) else 0)]
  apply sum_congr rfl
  intro j _
  by_cases hj:X j∈u
  · rw [if_pos hj]
    have he: (∑ i∈univ.filter (fun i=>f i=j),if X (f i)∈u then ENNReal.ofReal (Complex.normSq (a i)) else 0)=
        ∑ i∈univ.filter (fun i=>f i=j),ENNReal.ofReal (Complex.normSq (a i)) := by
      apply sum_congr rfl
      intro i hi
      simp [(mem_filter.mp hi).2,hj]
    rw [he,←ENNReal.ofReal_sum_of_nonneg (fun i _=>Complex.normSq_nonneg _),Finset.sum_filter]
  · rw [if_neg hj]
    exact sum_eq_zero fun i hi=>by simp [(mem_filter.mp hi).2,hj]

variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V]

abbrev wordLevels (E:V→ℝ) (n:ℕ) := Levels (energy (K:=Fin n) E)
def wordLevelEnergy (E:V→ℝ) (n:ℕ) (i:wordLevels E n) : ℝ:=i.val
def wordLevelAmp (E:V→ℝ) (b:V→ℂ) (n:ℕ) (i:wordLevels E n) : ℂ:=
  groupedAmp (label (energy (K:=Fin n) E)) (wordAmp b) i

lemma wordLevelAmp_norm (E:V→ℝ) (b:V→ℂ) (n:ℕ) (hb:∑ i,Complex.normSq (b i)=1) :
    ∑ i,Complex.normSq (wordLevelAmp E b n i)=1 :=
  groupedAmp_norm _ _ (wordAmp_sum b hb n)

lemma wordLevel_nonzero (E:V→ℝ) (n:ℕ) (hE:∀ i,E i≠0) (i:wordLevels E n) :
    wordLevelEnergy E n i≠0 := by
  obtain ⟨w,_,he⟩:=Finset.mem_image.mp i.property
  rw [wordLevelEnergy,←he]
  exact Finset.prod_ne_zero_iff.mpr fun j _=>hE _

lemma wordLevel_card (E:V→ℝ) (n:ℕ) :
    Fintype.card (wordLevels E n)≤(n+1)^Fintype.card V := by
  rw [Fintype.card_coe]
  exact FractalTimeGrouping.distinct_product_energies_le E n

/-- Grouped word-energy CLT, with physical positive log deviation and
the same normalization as the manuscript. Grouping preserves exactly
the word law, and reflection of the negative-log CLT is Gaussian. -/
theorem groupedWordLog_CLT (E:V→ℝ) (b:V→ℂ) (m σ:ℝ) (scale:ℕ→ℝ) (depth:ℕ→ℕ)
    (c:ℝ) (hE:∀ i,E i≠0) (hσ:0<σ) (hn:∀ n,0<scale n)
    (hb:∑ i,Complex.normSq (b i)=1)
    (h0:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/σ)=0)
    (h1:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/σ)^2=1)
    (hdepth:Tendsto depth atTop atTop)
    (hc:Tendsto (fun n=>σ*Real.sqrt (depth n:ℝ)/scale n) atTop (𝓝 c)) :
    Tendsto (fun n=>specProb (fun i=>Complex.normSq (wordLevelAmp E b (depth n) i))
      (fun i=>(Real.log |wordLevelEnergy E (depth n) i|+(depth n:ℝ)*m)/scale n)
      (fun _=>Complex.normSq_nonneg _) (wordLevelAmp_norm E b (depth n) hb)) atTop
      (𝓝 (scaledProb stdGauss c)) := by
  have h:=blockLogProb_CLT E b m σ scale depth c hE hσ hn hb h0 h1 hdepth hc
  have h':=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (f:=fun x:ℝ=> -x) (by fun_prop)
  have hlim : (scaledProb stdGauss c).map (fun x:ℝ=> -x)=scaledProb stdGauss c := by
    apply Subtype.ext
    change ((scaledProb stdGauss c).map (fun x:ℝ=> -x):Measure ℝ)=(scaledProb stdGauss c:Measure ℝ)
    rw [ProbabilityMeasure.toMeasure_map,scaledGauss_measure,gaussianReal_map_neg]
    simp
  rw [hlim] at h'
  apply h'.congr
  intro n
  apply Subtype.ext
  change ((specProb _ _ _ _).map (fun x:ℝ=> -x):Measure ℝ)=((specProb _ _ _ _:ProbabilityMeasure ℝ):Measure ℝ)
  rw [ProbabilityMeasure.toMeasure_map]
  change (atomMeasure (fun u:Fin (depth n)→V=>Complex.normSq (wordAmp b u))
    (normLog (energy E) ((depth n:ℝ)*m) (scale n))).map (fun x:ℝ=> -x)=_
  rw [atomMeasure_map _ _ _ (by fun_prop)]
  have he : (fun x:ℝ=> -x)∘normLog (energy E) ((depth n:ℝ)*m) (scale n)=
    (fun i:wordLevels E (depth n)=>(Real.log |wordLevelEnergy E (depth n) i|+(depth n:ℝ)*m)/scale n) ∘
      label (energy (K:=Fin (depth n)) E) := by
    funext u
    simp [Function.comp_def,normLog,logMagnitude,wordLevelEnergy,label]
    ring
  rw [he]
  exact atomMeasure_grouped _ _ _

lemma wordLevel_entropy (E:V→ℝ) (b:V→ℂ) (n:ℕ) :
    entropy (fun i=>Complex.normSq (wordLevelAmp E b n i))=FractalEnergyEntropy.H E b n := by
  simp_rw [wordLevelAmp,groupedAmp_mass]
  rfl

#print axioms atomMeasure_grouped
#print axioms wordLevel_card
#print axioms groupedWordLog_CLT
#print axioms wordLevel_entropy
end FractalFiniteInfoEntropy
