import FractalFiniteInfoEntropyClockContinuity

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

def dilateClock (ν:Measure ℝ) (c:ℝ) := Measure.map (fun t:ℝ=>c*t) ν

lemma dilateClock_prob (ν:Measure ℝ) [IsProbabilityMeasure ν] (c:ℝ) :
    IsProbabilityMeasure (dilateClock ν c) := by
  constructor
  rw [dilateClock,Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

def marginalClock (ν:Measure ℝ) (F:R→ℝ) (b:R→ℂ) : Measure ℝ :=
  ∑ j,ENNReal.ofReal (Complex.normSq (b j)) • dilateClock ν (F j)

lemma marginalClock_prob (ν:Measure ℝ) [IsProbabilityMeasure ν] (F:R→ℝ) (b:R→ℂ)
    (hb:∑ j,Complex.normSq (b j)=1) : IsProbabilityMeasure (marginalClock ν F b) := by
  constructor
  simp only [marginalClock,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  have he (j:R):dilateClock ν (F j) Set.univ=1:= (dilateClock_prob ν (F j)).measure_univ
  simp_rw [he,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>Complex.normSq_nonneg _),hb,ENNReal.ofReal_one]

lemma timedDensity_dilate (ν:Measure ℝ) [IsProbabilityMeasure ν] (c:ℝ) (E:S→ℝ) (a:S→ℂ)
    (T:ℝ) :
    timedDensity (dilateClock ν c) E a T=timedDensity ν E a (T*c) := by
  ext i j
  unfold timedDensity dilateClock
  rw [integral_map (by fun_prop : AEMeasurable (fun t:ℝ=>c*t) ν)]
  · apply integral_congr_ae
    filter_upwards [] with t
    rw [phase_scale,phase_scale,show c*(T*E i)=T*c*E i by ring,
      show c*(T*E j)=T*c*E j by ring]
  · exact ((continuous_const.mul (continuous_phase _)).mul
      (Complex.continuous_conj.comp (continuous_const.mul (continuous_phase _)))).aestronglyMeasurable

lemma timedDensity_marginalClock (ν:Measure ℝ) [IsProbabilityMeasure ν] (F:R→ℝ) (b:R→ℂ)
    (E:S→ℝ) (a:S→ℂ) (T:ℝ) :
    timedDensity (marginalClock ν F b) E a T=
      ∑ j,(Complex.normSq (b j):ℂ) • timedDensity ν E a (T*F j) := by
  ext i k
  unfold marginalClock timedDensity
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure,ENNReal.toReal_ofReal (Complex.normSq_nonneg _),Matrix.sum_apply,
      Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    apply sum_congr rfl
    intro j _
    exact congrArg (fun M:Matrix S S ℂ=>Complex.normSq (b j)*M i k) (timedDensity_dilate ν (F j) E a T)
  · intro j _
    letI:=dilateClock_prob ν (F j)
    exact (timeEntry_integrable (dilateClock ν (F j)) E a T i k).smul_measure ENNReal.ofReal_ne_top

theorem timedLeft_clock (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    leftReduction (timedJoint ν E F a b T)=timedDensity (marginalClock ν F b) E a T := by
  rw [timedLeft_mixture,timedDensity_marginalClock]

theorem timedRight_clock (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    rightReduction (timedJoint ν E F a b T)=timedDensity (marginalClock ν E a) F b T := by
  rw [timedRight_mixture,timedDensity_marginalClock]

#print axioms marginalClock_prob
#print axioms timedDensity_dilate
#print axioms timedLeft_clock
#print axioms timedRight_clock
end FractalFiniteInfoEntropy
