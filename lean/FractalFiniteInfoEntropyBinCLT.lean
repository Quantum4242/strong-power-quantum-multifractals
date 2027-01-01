import FractalFiniteInfoEntropyBinOccupancy

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo
set_option backward.isDefEq.respectTransparency false

lemma sumLaw_atomic {S R:Type*} [Fintype S] [Fintype R]
    (a:S→ℂ) (b:R→ℂ) (X:S→ℝ) (Y:R→ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1) :
    (sumLaw (specProb (fun i=>Complex.normSq (a i)) X (fun _=>Complex.normSq_nonneg _) ha)
      (specProb (fun j=>Complex.normSq (b j)) Y (fun _=>Complex.normSq_nonneg _) hb):Measure ℝ)=
      atomMeasure (fun z:S×R=>Complex.normSq (a z.1)*Complex.normSq (b z.2)) (fun z=>X z.1+Y z.2) := by
  unfold sumLaw
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change ((atomMeasure _ X).prod (atomMeasure _ Y)).map _=_
  rw [atomMeasure_prod _ _ _ _ (fun _=>Complex.normSq_nonneg _) (fun _=>Complex.normSq_nonneg _),
    atomMeasure_map _ _ _ (by fun_prop)]
  rfl

lemma sumLaw_pairProb {S R:Type*} [Fintype S] [Fintype R]
    (a:S→ℂ) (b:R→ℂ) (X:S→ℝ) (Y:R→ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (A:Set ℝ) (hA:MeasurableSet A) :
    (sumLaw (specProb (fun i=>Complex.normSq (a i)) X (fun _=>Complex.normSq_nonneg _) ha)
      (specProb (fun j=>Complex.normSq (b j)) Y (fun _=>Complex.normSq_nonneg _) hb):Measure ℝ).real A=
      pairProb a b (fun i j=>X i+Y j∈A) := by
  rw [sumLaw_atomic a b X Y ha hb,atomMeasure_real _ _ _ hA (fun _=>mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
  simp [lawMass,pairProb,Fintype.sum_prod_type]

/-- CLT convergence of the actual pair-threshold probabilities for every
continuity set of the limiting sum law. -/
theorem pairProb_CLT {I J:ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,Fintype (J n)]
    (a:(n:ℕ)→I n→ℂ) (b:(n:ℕ)→J n→ℂ) (X:(n:ℕ)→I n→ℝ) (Y:(n:ℕ)→J n→ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (μ κ:ProbabilityMeasure ℝ)
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 μ))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 κ))
    (A:Set ℝ) (hA:MeasurableSet A) (hfront:(sumLaw μ κ:Measure ℝ) (frontier A)=0) :
    Tendsto (fun n=>pairProb (a n) (b n) (fun i j=>X n i+Y n j∈A)) atTop (𝓝 ((sumLaw μ κ:Measure ℝ).real A)) := by
  have h:=continuous_sumLaw.continuousAt.tendsto.comp (hX.prodMk_nhds hY)
  have ht:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (E:=A) h hfront
  have hr:=(ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  apply hr.congr
  intro n
  exact sumLaw_pairProb (a n) (b n) (X n) (Y n) (ha n) (hb n) A hA

lemma sumLaw_scaled_atomless (α β:ℝ) (hβ:0<β) :
    NullSingletonClass (sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β):Measure ℝ) := by
  letI:=scaledGauss_atomless β hβ.ne'
  exact sumLaw_nullSingleton _ _

theorem pairProb_fast_CLT {I J:ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,Fintype (J n)]
    (a:(n:ℕ)→I n→ℂ) (b:(n:ℕ)→J n→ℂ) (X:(n:ℕ)→I n→ℝ) (Y:(n:ℕ)→J n→ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (α β s:ℝ) (hβ:0<β)
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss α)))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 (scaledProb stdGauss β))) :
    Tendsto (fun n=>pairProb (a n) (b n) (fun i j=>0<X n i+Y n j+s)) atTop
      (𝓝 ((sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β):Measure ℝ).real (Ioi (-s)))) := by
  letI:=sumLaw_scaled_atomless α β hβ
  have hfront : (sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β):Measure ℝ) (frontier (Ioi (-s)))=0:=by
    rw [frontier_Ioi,measure_singleton]
  apply (pairProb_CLT a b X Y ha hb _ _ hX hY (Ioi (-s)) measurableSet_Ioi hfront).congr
  intro n
  unfold pairProb
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hiff : X n i+Y n j∈Ioi (-s) ↔ 0<X n i+Y n j+s := by simp only [Set.mem_Ioi]; constructor <;> intro h <;> linarith
  simp [hiff]

#print axioms sumLaw_pairProb
#print axioms pairProb_CLT
#print axioms pairProb_fast_CLT
end FractalFiniteInfoEntropy
