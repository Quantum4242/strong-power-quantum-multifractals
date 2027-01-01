import FractalFiniteInfoEntropyBinTolerance

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem atomic_set_CLT {I:ℕ→Type*} [∀ n,Fintype (I n)]
    (a:(n:ℕ)→I n→ℂ) (X:(n:ℕ)→I n→ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (μ:ProbabilityMeasure ℝ)
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 μ))
    (A:Set ℝ) (hA:MeasurableSet A) (hfront:(μ:Measure ℝ) (frontier A)=0) :
    Tendsto (fun n=>∑ i,if X n i∈A then Complex.normSq (a n i) else 0) atTop (𝓝 ((μ:Measure ℝ).real A)) := by
  have ht:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (E:=A) hX hfront
  have hr:=(ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  apply hr.congr
  intro n
  change (atomMeasure (fun i=>Complex.normSq (a n i)) (X n)).real A=_
  rw [atomMeasure_real _ _ _ hA (fun _=>Complex.normSq_nonneg _)]
  rfl

theorem logBin_error_CLT {I J:ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,Fintype (J n)]
    (a:(n:ℕ)→I n→ℂ) (b:(n:ℕ)→J n→ℂ) (X:(n:ℕ)→I n→ℝ) (Y:(n:ℕ)→J n→ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (α β s l w m:ℝ) (hβ:0<β) (hw:0<w) (hm:0<m) (k:ℕ)
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss α)))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 (scaledProb stdGauss β))) :
    Tendsto (fun n=>(∑ j,if Y n j<l∨l+k*w≤Y n j then Complex.normSq (b n j) else 0)+
      (∑ i,∑ j,if |X n i+Y n j+s|<m+w then Complex.normSq (a n i)*Complex.normSq (b n j) else 0)) atTop
      (𝓝 (((scaledProb stdGauss β:Measure ℝ).real (Iio l∪Ici (l+k*w)))+
        ((sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β):Measure ℝ).real
          (Ioo (-s-(m+w)) (-s+(m+w)))))) := by
  let μ:=scaledProb stdGauss β
  let κ:=sumLaw (scaledProb stdGauss α) μ
  letI:=scaledGauss_atomless β hβ.ne'
  letI:=sumLaw_scaled_atomless α β hβ
  have hfront : (μ:Measure ℝ) (frontier (Iio l∪Ici (l+k*w)))=0 := by
    apply measure_mono_null ((frontier_union_subset (Iio l) (Ici (l+k*w))).trans (union_subset_union inter_subset_left inter_subset_right))
    rw [frontier_Iio,frontier_Ici]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have htail:=atomic_set_CLT b Y hb μ hY _ (measurableSet_Iio.union measurableSet_Ici) hfront
  have hstrip : (κ:Measure ℝ) (frontier (Ioo (-s-(m+w)) (-s+(m+w))))=0 := by
    rw [frontier_Ioo (by linarith : -s-(m+w)< -s+(m+w))]
    have hh : ({-s-(m+w),-s+(m+w)}:Set ℝ)={-s-(m+w)}∪{-s+(m+w)}:=by ext; simp [or_comm]
    rw [hh]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hpair:=pairProb_CLT a b X Y ha hb _ _ hX hY _ measurableSet_Ioo hstrip
  apply (htail.add hpair).congr
  intro n
  congr 1
  · simp [Set.mem_union,Set.mem_Iio,Set.mem_Ici]
  unfold pairProb
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hiff : X n i+Y n j∈Ioo (-s-(m+w)) (-s+(m+w)) ↔ |X n i+Y n j+s|<m+w := by
    rw [abs_lt]
    simp only [Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simp [hiff]

#print axioms atomic_set_CLT
#print axioms logBin_error_CLT
end FractalFiniteInfoEntropy
