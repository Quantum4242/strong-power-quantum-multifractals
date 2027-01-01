import FractalFiniteInfoEntropyScale
import FractalDensityMarginals

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

/-- Joint finite-window density of the actual product-energy evolution. -/
def timedJoint (ν:Measure ℝ) (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    Matrix (S×R) (S×R) ℂ :=
  timedDensity ν (productEnergy E F) (productAmp a b) T

lemma productAmp_norm (a:S→ℂ) (b:R→ℂ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1) :
    ∑ z,Complex.normSq (productAmp a b z)=1 := by
  simp only [productAmp,Complex.normSq_mul,Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,hb,mul_one]
  exact ha

lemma timedJoint_psd (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) : (timedJoint ν E F a b T).PosSemidef :=
  timedDensity_psd _ _ _ _

lemma timedJoint_trace (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) (ha:∑ i,Complex.normSq (a i)=1)
    (hb:∑ j,Complex.normSq (b j)=1) : (timedJoint ν E F a b T).trace=1 :=
  timedDensity_trace _ _ _ _ (productAmp_norm a b ha hb)

theorem timedLeft_mixture (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    leftReduction (timedJoint ν E F a b T)=
      ∑ j,(Complex.normSq (b j):ℂ) • timedDensity ν E a (T*F j) := by
  ext i k
  simp only [leftReduction,timedJoint,timedDensity_entry,productEnergy,productAmp,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  apply sum_congr rfl
  intro j _
  rw [show T*(E i*F j-E k*F j)=(T*F j)*(E i-E k) by ring,←Complex.mul_conj]
  ring

theorem timedRight_mixture (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    rightReduction (timedJoint ν E F a b T)=
      ∑ i,(Complex.normSq (a i):ℂ) • timedDensity ν F b (T*E i) := by
  ext j k
  simp only [rightReduction,timedJoint,timedDensity_entry,productEnergy,productAmp,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  apply sum_congr rfl
  intro i _
  rw [show T*(E i*F j-E i*F k)=(T*E i)*(F j-F k) by ring,←Complex.mul_conj]
  ring

lemma timedLeft_psd (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    (leftReduction (timedJoint ν E F a b T)).PosSemidef := by
  rw [timedLeft_mixture]
  apply Matrix.posSemidef_sum
  intro j _
  exact (timedDensity_psd ν E a (T*F j)).smul (by exact_mod_cast Complex.normSq_nonneg (b j))

lemma timedRight_psd (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    (rightReduction (timedJoint ν E F a b T)).PosSemidef := by
  rw [timedRight_mixture]
  apply Matrix.posSemidef_sum
  intro j _
  exact (timedDensity_psd ν F b (T*E j)).smul (by exact_mod_cast Complex.normSq_nonneg (a j))

lemma timedLeft_trace (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) (ha:∑ i,Complex.normSq (a i)=1)
    (hb:∑ j,Complex.normSq (b j)=1) :
    (leftReduction (timedJoint ν E F a b T)).trace=1 := by
  rw [timedLeft_mixture,Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, timedDensity_trace ν E a _ ha,smul_eq_mul,mul_one]
  exact_mod_cast hb

lemma timedRight_trace (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) (ha:∑ i,Complex.normSq (a i)=1)
    (hb:∑ j,Complex.normSq (b j)=1) :
    (rightReduction (timedJoint ν E F a b T)).trace=1 := by
  rw [timedRight_mixture,Matrix.trace_sum]
  simp_rw [Matrix.trace_smul,timedDensity_trace ν F b _ hb,smul_eq_mul,mul_one]
  exact_mod_cast ha

def observedQMI (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) : ℝ :=
  spectralEntropy (leftReduction (timedJoint ν E F a b T)) (timedLeft_psd ν E F a b T).isHermitian+
  spectralEntropy (rightReduction (timedJoint ν E F a b T)) (timedRight_psd ν E F a b T).isHermitian-
  spectralEntropy (timedJoint ν E F a b T) (timedJoint_psd ν E F a b T).isHermitian

#print axioms timedLeft_mixture
#print axioms timedRight_mixture
#print axioms timedLeft_psd
#print axioms timedRight_psd
#print axioms timedLeft_trace
#print axioms timedRight_trace
end FractalFiniteInfoEntropy
