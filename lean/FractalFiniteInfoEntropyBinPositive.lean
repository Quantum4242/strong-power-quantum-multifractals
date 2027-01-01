import FractalFiniteInfoEntropyLogEndpoint
import FractalFiniteInfoScaledCLT

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo
set_option backward.isDefEq.respectTransparency false

lemma scaledGauss_interval_pos (c u v:ℝ) (hc:0<c) (huv:u<v) :
    0<(scaledProb stdGauss c : Measure ℝ) (Ioo u v) := by
  unfold scaledProb stdGauss
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (by fun_prop) measurableSet_Ioo]
  have he:(fun x:ℝ=>c*x) ⁻¹' Ioo u v=Ioo (u/c) (v/c) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ioo]
    rw [div_lt_iff₀ hc,lt_div_iff₀ hc,mul_comm x c]
  rw [he]
  by_contra! hz
  have hzero:gaussianReal 0 1 (Ioo (u/c) (v/c))=0:=le_antisymm hz bot_le
  have hz':volume (Ioo (u/c) (v/c))=0:=gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
  rw [Real.volume_Ioo] at hz'
  have hp : 0<v/c-u/c :=sub_pos.mpr ((div_lt_div_iff_of_pos_right hc).mpr huv)
  exact (ENNReal.ofReal_pos.mpr hp).ne' hz'

lemma scaledGauss_interval_null_frontier (c u v:ℝ) (hc:0<c) (huv:u<v) :
    scaledProb stdGauss c (frontier (Ioo u v))=0 := by
  rw [frontier_Ioo huv]
  haveI :=scaledGauss_atomless c hc.ne'
  change ((scaledProb stdGauss c:Measure ℝ) {u,v}).toNNReal=0
  have h:(scaledProb stdGauss c:Measure ℝ) {u,v}=0 := by
    rw [show ({u,v}:Set ℝ)={u}∪{v} by ext; simp [or_comm]]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  rw [h,ENNReal.toNNReal_zero]

/-- Every nonempty open interval has eventually positive actual finite
spectral mass when its atomic law converges to a nondegenerate normal. -/
theorem finite_interval_eventually_pos {I:ℕ→Type*} [∀ n,Fintype (I n)]
    (p:(n:ℕ)→I n→ℝ) (X:(n:ℕ)→I n→ℝ)
    (hp:∀ n i,0≤p n i) (hs:∀ n,∑ i,p n i=1)
    (c:ℝ) (hc:0<c)
    (hCLT:Tendsto (fun n=>specProb (p n) (X n) (hp n) (hs n)) atTop (𝓝 (scaledProb stdGauss c)))
    (u v:ℝ) (huv:u<v) :
    ∀ᶠ n in atTop,0<∑ i,if u<X n i∧X n i<v then p n i else 0 := by
  have h:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hCLT
    (scaledGauss_interval_null_frontier c u v hc huv)
  have h' := NNReal.tendsto_coe.mpr h
  have hp' : 0<((scaledProb stdGauss c (Ioo u v):NNReal):ℝ) := by
    change 0<((scaledProb stdGauss c:Measure ℝ) (Ioo u v)).toReal
    exact ENNReal.toReal_pos (scaledGauss_interval_pos c u v hc huv).ne'
      (measure_ne_top _ _)
  filter_upwards [h'.eventually (lt_mem_nhds hp')] with n hn
  have he : ((specProb (p n) (X n) (hp n) (hs n) (Ioo u v):NNReal):ℝ)=
      ∑ i,if u<X n i∧X n i<v then p n i else 0 := by
    change (atomMeasure (p n) (X n)).real (Ioo u v)=_
    rw [atomMeasure_real _ _ _ measurableSet_Ioo (hp n)]
    simp [lawMass,Set.mem_Ioo]
  rwa [←he]

#print axioms scaledGauss_interval_pos
#print axioms finite_interval_eventually_pos
end FractalFiniteInfoEntropy
