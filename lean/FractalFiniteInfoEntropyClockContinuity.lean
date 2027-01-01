import FractalFiniteInfoEntropyCommonMass

noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate ENNReal
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

def binaryClock (μ ν:Measure ℝ) (δ:ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-δ) • μ + ENNReal.ofReal δ • ν

lemma binaryClock_prob (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) : IsProbabilityMeasure (binaryClock μ ν δ) := by
  constructor
  simp [binaryClock,←ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ]

lemma timedDensity_binaryClock (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) (E:S→ℝ) (a:S→ℂ) (T:ℝ) :
    timedDensity (binaryClock μ ν δ) E a T =
      binaryMix (timedDensity μ E a T) (timedDensity ν E a T) δ := by
  ext i j
  unfold timedDensity binaryClock binaryMix
  rw [integral_add_measure ((timeEntry_integrable μ E a T i j).smul_measure ENNReal.ofReal_ne_top)
    ((timeEntry_integrable ν E a T i j).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1),ENNReal.toReal_ofReal hδ,
    Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

/-- Actual timed-density entropy continuity for clock laws with common
probability mass 1−δ, directly from linearity of the physical integral. -/
theorem clockEntropy_commonMass (μ ν κ:Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) (E:S→ℝ) (a:S→ℂ) (T:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) :
    letI :=binaryClock_prob μ ν δ hδ hδ1
    letI :=binaryClock_prob μ κ δ hδ hδ1
    |spectralEntropy (timedDensity (binaryClock μ ν δ) E a T)
       (timedDensity_psd (binaryClock μ ν δ) E a T).isHermitian-
     spectralEntropy (timedDensity (binaryClock μ κ δ) E a T)
       (timedDensity_psd (binaryClock μ κ δ) E a T).isHermitian|≤
      entropy (binaryWeight δ)+δ*Real.log (Fintype.card S:ℝ) := by
  letI := binaryClock_prob μ ν δ hδ hδ1
  letI := binaryClock_prob μ κ δ hδ hδ1
  have h:=commonMass_entropy (timedDensity μ E a T) (timedDensity ν E a T)
    (timedDensity κ E a T) (timedDensity_psd μ E a T) (timedDensity_psd ν E a T)
    (timedDensity_psd κ E a T) (timedDensity_trace μ E a T ha)
    (timedDensity_trace ν E a T ha) (timedDensity_trace κ E a T ha) δ hδ hδ1
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,←timedDensity_binaryClock μ ν δ hδ hδ1 E a T,
      ←timedDensity_binaryClock μ κ δ hδ hδ1 E a T] at h
  rwa [←rootEntropy_charpoly,←rootEntropy_charpoly]

#print axioms binaryClock_prob
#print axioms timedDensity_binaryClock
#print axioms clockEntropy_commonMass
end FractalFiniteInfoEntropy
