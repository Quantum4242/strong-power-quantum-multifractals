import FractalFiniteInfoEntropyQMI

noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Nonempty R]

lemma leftReduction_binaryMix (A B:Matrix (S×R) (S×R) ℂ) (δ:ℝ) :
    leftReduction (binaryMix A B δ)=binaryMix (leftReduction A) (leftReduction B) δ := by
  ext i j
  simp only [leftReduction,binaryMix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,←Finset.mul_sum]

lemma rightReduction_binaryMix (A B:Matrix (S×R) (S×R) ℂ) (δ:ℝ) :
    rightReduction (binaryMix A B δ)=binaryMix (rightReduction A) (rightReduction B) δ := by
  ext i j
  simp only [rightReduction,binaryMix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,←Finset.mul_sum]

lemma timedJoint_binaryClock (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    timedJoint (binaryClock μ ν δ) E F a b T=
      binaryMix (timedJoint μ E F a b T) (timedJoint ν E F a b T) δ :=
  timedDensity_binaryClock μ ν δ hδ hδ1 _ _ _

/-- Actual mixed QMI continuity under replacing only residual clock
mass δ. After exact energy grouping both dimensions grow polynomially,
so the error divided by log depth is O(δ), uniformly in the clock. -/
theorem observedQMI_commonMass (μ ν κ:Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1) :
    letI :=binaryClock_prob μ ν δ hδ hδ1
    letI :=binaryClock_prob μ κ δ hδ hδ1
    |observedQMI (binaryClock μ ν δ) E F a b T-observedQMI (binaryClock μ κ δ) E F a b T|≤
      3*entropy (binaryWeight δ)+2*δ*(Real.log (Fintype.card S:ℝ)+Real.log (Fintype.card R:ℝ)) := by
  letI :=binaryClock_prob μ ν δ hδ hδ1
  letI :=binaryClock_prob μ κ δ hδ hδ1
  let A:=fun ζ=>leftReduction (timedJoint ζ E F a b T)
  let B:=fun ζ=>rightReduction (timedJoint ζ E F a b T)
  let J:=fun ζ=>timedJoint ζ E F a b T
  have ha' := commonMass_entropy (A μ) (A ν) (A κ)
    (timedLeft_psd μ E F a b T) (timedLeft_psd ν E F a b T) (timedLeft_psd κ E F a b T)
    (timedLeft_trace μ E F a b T ha hb) (timedLeft_trace ν E F a b T ha hb)
    (timedLeft_trace κ E F a b T ha hb) δ hδ hδ1
  have hb' := commonMass_entropy (B μ) (B ν) (B κ)
    (timedRight_psd μ E F a b T) (timedRight_psd ν E F a b T) (timedRight_psd κ E F a b T)
    (timedRight_trace μ E F a b T ha hb) (timedRight_trace ν E F a b T ha hb)
    (timedRight_trace κ E F a b T ha hb) δ hδ hδ1
  have hj' := commonMass_entropy (J μ) (J ν) (J κ)
    (timedJoint_psd μ E F a b T) (timedJoint_psd ν E F a b T) (timedJoint_psd κ E F a b T)
    (timedJoint_trace μ E F a b T ha hb) (timedJoint_trace ν E F a b T ha hb)
    (timedJoint_trace κ E F a b T ha hb) δ hδ hδ1
  have hA (ζ:Measure ℝ) [IsProbabilityMeasure ζ] :
      A (binaryClock μ ζ δ)=binaryMix (A μ) (A ζ) δ := by
    unfold A
    rw [timedJoint_binaryClock μ ζ δ hδ hδ1,leftReduction_binaryMix]
  have hB (ζ:Measure ℝ) [IsProbabilityMeasure ζ] :
      B (binaryClock μ ζ δ)=binaryMix (B μ) (B ζ) δ := by
    unfold B
    rw [timedJoint_binaryClock μ ζ δ hδ hδ1,rightReduction_binaryMix]
  have hJ (ζ:Measure ℝ) [IsProbabilityMeasure ζ] :
      J (binaryClock μ ζ δ)=binaryMix (J μ) (J ζ) δ := timedJoint_binaryClock μ ζ δ hδ hδ1 _ _ _ _ _
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,←hA ν,←hA κ] at ha'
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,←hB ν,←hB κ] at hb'
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,←hJ ν,←hJ κ] at hj'
  unfold observedQMI
  simp_rw [←rootEntropy_charpoly]
  change |rootEntropy (A (binaryClock μ ν δ)).charpoly+rootEntropy (B (binaryClock μ ν δ)).charpoly-
    rootEntropy (J (binaryClock μ ν δ)).charpoly-
      (rootEntropy (A (binaryClock μ κ δ)).charpoly+rootEntropy (B (binaryClock μ κ δ)).charpoly-
        rootEntropy (J (binaryClock μ κ δ)).charpoly)|≤_
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hj'
  rw [abs_le] at ha' hb' hj' ⊢
  constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2,hj'.1,hj'.2]

#print axioms timedJoint_binaryClock
#print axioms observedQMI_commonMass
end FractalFiniteInfoEntropy
