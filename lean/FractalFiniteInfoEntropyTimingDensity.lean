import FractalFiniteInfoEntropyMixedBlocks
import FractalFiniteInfoTiming

noncomputable section
open Classical Finset MeasureTheory
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {S : Type*} [Fintype S] [DecidableEq S]

def timedDensity (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T:ℝ) : Matrix S S ℂ :=
  fun i j=>∫ t,(a i*phase (T*E i) t)*conj (a j*phase (T*E j) t) ∂ν

lemma timeEntry_integrable (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (a:S→ℂ)
    (T:ℝ) (i j:S) :
    Integrable (fun t=>(a i*phase (T*E i) t)*conj (a j*phase (T*E j) t)) ν := by
  have he (t:ℝ): (a i*phase (T*E i) t)*conj (a j*phase (T*E j) t)=
      (a i*conj (a j))*phase (T*E i-T*E j) t := by
    rw [map_mul,←phase_sub]
    ring
  simp_rw [he]
  exact (timing_integrable ν _).const_mul _

lemma timedDensity_entry (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (a:S→ℂ)
    (T:ℝ) (i j:S) :
    timedDensity ν E a T i j = (a i*conj (a j))*timingChar ν (T*(E i-E j)) := by
  unfold timedDensity timingChar
  have he (t:ℝ): (a i*phase (T*E i) t)*conj (a j*phase (T*E j) t)=
      (a i*conj (a j))*phase (T*(E i-E j)) t := by
    rw [show T*(E i-E j)=T*E i-T*E j by ring,map_mul,←phase_sub]
    ring
  simp_rw [he,integral_const_mul]

lemma timedDensity_hermitian (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T:ℝ) :
    (timedDensity ν E a T).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Complex.star_def,timedDensity]
  have hfun: (fun t:ℝ=>conj ((a j*phase (T*E j) t)*conj (a i*phase (T*E i) t))) =
    fun t=>(a i*phase (T*E i) t)*conj (a j*phase (T*E j) t) := by
    funext t
    simp only [map_mul,starRingEnd_self_apply]
    ring
  exact (integral_conj (μ:=ν) (f:=fun t=>(a j*phase (T*E j) t)*conj (a i*phase (T*E i) t))).symm.trans
    (congrArg (fun f:ℝ→ℂ=>∫ t,f t ∂ν) hfun)

lemma timedDensity_psd (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (a:S→ℂ) (T:ℝ) :
    (timedDensity ν E a T).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (timedDensity_hermitian ν E a T)
  intro x
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Complex.star_def,Finset.mul_sum,timedDensity]
  have he : ∑ i,∑ j,conj (x i)*((∫ t,(a i*phase (T*E i) t)*conj (a j*phase (T*E j) t) ∂ν)*x j) =
      ∫ t,∑ i,∑ j,conj (x i)*((a i*phase (T*E i) t)*conj (a j*phase (T*E j) t)*x j) ∂ν := by
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul,integral_mul_const]
      · intro j _
        exact ((timeEntry_integrable ν E a T i j).mul_const _).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact ((timeEntry_integrable ν E a T i j).mul_const _).const_mul _
  rw [he]
  have hpoint (t:ℝ) : ∑ i,∑ j,conj (x i)*((a i*phase (T*E i) t)*conj (a j*phase (T*E j) t)*x j) =
      (Complex.normSq (∑ i,conj (x i)*(a i*phase (T*E i) t)):ℂ) := by
    rw [←Complex.mul_conj,map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [map_mul,starRingEnd_self_apply]
    ring
  simp_rw [hpoint]
  have hcast : (∫ t,(Complex.normSq (∑ i,conj (x i)*(a i*phase (T*E i) t)):ℂ) ∂ν) = (∫ t,Complex.normSq (∑ i,conj (x i)*(a i*phase (T*E i) t)) ∂ν : ℝ) := integral_ofReal
  rw [hcast]
  exact_mod_cast integral_nonneg (fun t=>Complex.normSq_nonneg (∑ i,conj (x i)*(a i*phase (T*E i) t)))

lemma timedDensity_trace (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (a:S→ℂ)
    (T:ℝ) (ha:∑ i,Complex.normSq (a i)=1) :
    (timedDensity ν E a T).trace=1 := by
  simp only [Matrix.trace,Matrix.diag,timedDensity_entry,sub_self,mul_zero,timingChar_zero,mul_one,
    Complex.mul_conj,←Complex.ofReal_sum,ha,Complex.ofReal_one]

#print axioms timedDensity_entry
#print axioms timedDensity_hermitian
#print axioms timedDensity_psd
#print axioms timedDensity_trace
end FractalFiniteInfoEntropy
