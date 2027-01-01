import FractalFiniteInfoRenyiHighLimit
import FractalFiniteInfoEntropyBinOccupancy
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalPairEntropy FractalPurity FractalOverlap FractalFiniteInfo

/-- A nonempty interval of a nondegenerate Gaussian limit has uniformly
positive prelimit spectral mass, not merely individual positivity. -/
theorem finite_interval_uniform_pos {I:ℕ→Type*} [∀ n,Fintype (I n)]
    (p:(n:ℕ)→I n→ℝ) (X:(n:ℕ)→I n→ℝ)
    (hp:∀ n i,0≤p n i) (hs:∀ n,∑ i,p n i=1)
    (c:ℝ) (hc:0<c)
    (hCLT:Tendsto (fun n=>specProb (p n) (X n) (hp n) (hs n)) atTop (𝓝 (scaledProb stdGauss c)))
    (u v:ℝ) (huv:u<v) :
    ∃ m:ℝ,0<m ∧ ∀ᶠ n in atTop,m≤∑ i,if u<X n i∧X n i<v then p n i else 0:=by
  have h:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hCLT
    (scaledGauss_interval_null_frontier c u v hc huv)
  have h' := NNReal.tendsto_coe.mpr h
  let M:=((scaledProb stdGauss c (Ioo u v):NNReal):ℝ)
  have hp' : 0<M := by
    change 0<((scaledProb stdGauss c:Measure ℝ) (Ioo u v)).toReal
    exact ENNReal.toReal_pos (scaledGauss_interval_pos c u v hc huv).ne'
      (measure_ne_top _ _)
  refine ⟨M/2,by positivity,?_⟩
  filter_upwards [h'.eventually (eventually_gt_nhds (show M/2<M by linarith))] with n hn
  have he : ((specProb (p n) (X n) (hp n) (hs n) (Ioo u v):NNReal):ℝ)=
      ∑ i,if u<X n i∧X n i<v then p n i else 0 := by
    change (atomMeasure (p n) (X n)).real (Ioo u v)=_
    rw [atomMeasure_real _ _ _ measurableSet_Ioo (hp n)]
    simp [lawMass,Set.mem_Ioo]
  rw [he] at hn
  exact hn.le

def tailBin (l x:ℝ):Fin 2:=if x<l then 0 else 1

theorem tailBin_uniform_pos {I:ℕ→Type*} [∀ n,Fintype (I n)]
    (a:(n:ℕ)→I n→ℂ) (X:(n:ℕ)→I n→ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1)
    (c l:ℝ) (hc:0<c)
    (hCLT:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss c))):
    ∃ m:ℝ,0<m ∧ ∀ᶠ n in atTop,∀ i:Fin 2,m≤partMass (a n) (tailBin l ∘ X n) i:=by
  obtain ⟨m0,hm0,h0⟩:=finite_interval_uniform_pos (fun n i=>Complex.normSq (a n i)) X
    (fun _ _=>Complex.normSq_nonneg _) ha c hc hCLT (l-1) l (by linarith)
  obtain ⟨m1,hm1,h1⟩:=finite_interval_uniform_pos (fun n i=>Complex.normSq (a n i)) X
    (fun _ _=>Complex.normSq_nonneg _) ha c hc hCLT l (l+1) (by linarith)
  refine ⟨min m0 m1,lt_min hm0 hm1,?_⟩
  filter_upwards [h0,h1] with n hn0 hn1
  intro i
  fin_cases i
  · apply (min_le_left m0 m1).trans (hn0.trans _)
    unfold partMass
    apply sum_le_sum
    intro j _
    by_cases h:l-1<X n j∧X n j<l
    · simp [h,tailBin,h.2]
    · rw [if_neg h]; exact ite_nonneg (Complex.normSq_nonneg _) le_rfl
  · apply (min_le_right m0 m1).trans (hn1.trans _)
    unfold partMass
    apply sum_le_sum
    intro j _
    by_cases h:l<X n j∧X n j<l+1
    · simp [h,tailBin,not_lt_of_ge h.1.le]
    · rw [if_neg h]; exact ite_nonneg (Complex.normSq_nonneg _) le_rfl
#print axioms finite_interval_uniform_pos
#print axioms tailBin_uniform_pos
end FractalFiniteInfoEntropy
