import FractalFiniteInfoEntropyBinMass

noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalCesaro
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {R K : Type*} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype K] [DecidableEq K]

lemma timingChar_dilate (ν:Measure ℝ) (c u:ℝ) :
    timingChar (dilateClock ν c) u=timingChar ν (c*u) := by
  unfold timingChar dilateClock
  rw [integral_map (by fun_prop : AEMeasurable (fun t:ℝ=>c*t) ν)
    (continuous_phase u).aestronglyMeasurable]
  simp_rw [phase_scale]

lemma timingChar_marginalClock (ν:Measure ℝ) [IsProbabilityMeasure ν] (F:R→ℝ) (b:R→ℂ)
    (u:ℝ) :
    timingChar (marginalClock ν F b) u =
      ∑ j,(Complex.normSq (b j):ℂ)*timingChar ν (F j*u) := by
  unfold marginalClock
  rw [timingChar,integral_finsetSum_measure]
  · simp only [integral_smul_measure,ENNReal.toReal_ofReal (Complex.normSq_nonneg _),Complex.real_smul]
    apply sum_congr rfl
    intro j _
    exact congrArg (fun z:ℂ=>(Complex.normSq (b j):ℂ)*z) (timingChar_dilate ν (F j) u)
  · intro j _
    letI:=dilateClock_prob ν (F j)
    exact (timing_integrable (dilateClock ν (F j)) u).smul_measure ENNReal.ofReal_ne_top

/-- A bin-conditioned characteristic kernel inherits any uniform
pointwise approximation from the original timing law over that bin. -/
theorem binKernel_bound (ν:Measure ℝ) [IsProbabilityMeasure ν] (F:R→ℝ) (b:R→ℂ)
    (f:R→K) (r:K) (hr:0<partMass b f r) (u ε:ℝ) (c:ℂ) (hε:0≤ε)
    (h:∀ j,f j=r→‖timingChar ν (F j*u)-c‖≤ε) :
    ‖timingChar (marginalClock ν F (partAmp b f r)) u-c‖≤ε := by
  let q:=partAmp b f r
  have hs:∑ j,Complex.normSq (q j)=1:=partAmp_norm b f r hr
  rw [timingChar_marginalClock]
  have he : (∑ j,(Complex.normSq (q j):ℂ)*timingChar ν (F j*u))-c =
      ∑ j,(Complex.normSq (q j):ℂ)*(timingChar ν (F j*u)-c):=by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,←Complex.ofReal_sum,hs,Complex.ofReal_one,one_mul]
  change ‖(∑ j,(Complex.normSq (q j):ℂ)*timingChar ν (F j*u))-c‖≤ε
  rw [he]
  calc
    _≤∑ j,‖(Complex.normSq (q j):ℂ)*(timingChar ν (F j*u)-c)‖:=norm_sum_le _ _
    _≤∑ j,Complex.normSq (q j)*ε:=by
      apply sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _)]
      by_cases hz:q j=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (h j (partAmp_visible b f r j hz)) (Complex.normSq_nonneg _)
    _=ε:=by rw [←Finset.sum_mul,hs,one_mul]

#print axioms timingChar_dilate
#print axioms timingChar_marginalClock
#print axioms binKernel_bound
end FractalFiniteInfoEntropy
