import FractalFiniteInfoEntropyMarginalLimit

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo
set_option backward.isDefEq.respectTransparency false

lemma scaledGauss_measure (c:ℝ) :
    (scaledProb stdGauss c:Measure ℝ)=gaussianReal 0 ⟨c^2,sq_nonneg _⟩ := by
  unfold scaledProb
  rw [ProbabilityMeasure.toMeasure_map]
  change (gaussianReal 0 1).map (fun x=>c*x)=_
  rw [gaussianReal_map_const_mul]
  simp
  congr 1

theorem sumLaw_scaledGauss (α β:ℝ) :
    sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β) =
      scaledProb stdGauss (Real.sqrt (α^2+β^2)) := by
  apply Subtype.ext
  change (sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β):Measure ℝ) = (scaledProb stdGauss (Real.sqrt (α^2+β^2)):Measure ℝ)
  unfold sumLaw
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    scaledGauss_measure,scaledGauss_measure,scaledGauss_measure]
  change (gaussianReal 0 ⟨α^2,sq_nonneg _⟩) ∗ (gaussianReal 0 ⟨β^2,sq_nonneg _⟩) =
      gaussianReal 0 ⟨(Real.sqrt (α^2+β^2))^2,sq_nonneg _⟩
  rw [gaussianReal_conv_gaussianReal,zero_add]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_add,NNReal.coe_mk]
  exact (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm

theorem sumLaw_standard (α β:ℝ) (h:α^2+β^2=1) :
    sumLaw (scaledProb stdGauss α) (scaledProb stdGauss β)=stdGauss := by
  rw [sumLaw_scaledGauss,h,Real.sqrt_one]
  apply Subtype.ext
  change (scaledProb stdGauss 1:Measure ℝ)=(stdGauss:Measure ℝ)
  rw [scaledGauss_measure]
  simp [stdGauss]
  congr 1

#print axioms scaledGauss_measure
#print axioms sumLaw_scaledGauss
#print axioms sumLaw_standard
end FractalFiniteInfoEntropy
