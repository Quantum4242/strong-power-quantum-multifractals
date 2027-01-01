import FractalFiniteInfoEntropyGrouping

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ComplexOrder Matrix ComplexConjugate BigOperators Topology
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S R : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R] [DecidableEq R]

def partMass (a:S→ℂ) (f:S→R) (r:R) : ℝ :=
  ∑ i,if f i=r then Complex.normSq (a i) else 0

def partAmp (a:S→ℂ) (f:S→R) (r:R) (i:S) : ℂ :=
  if f i=r then a i/(Real.sqrt (partMass a f r):ℂ) else 0

lemma timedPart_mass (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (a:S→ℂ)
    (T:ℝ) (f:S→R) (r:R) :
    mixedPartWeight (timedDensity ν E a T) f r=partMass a f r := by
  unfold mixedPartWeight partMass
  simp_rw [timedDensity_entry,sub_self,mul_zero,timingChar_zero,mul_one,Complex.mul_conj,Complex.ofReal_re]

lemma partAmp_norm (a:S→ℂ) (f:S→R) (r:R) (hr:0<partMass a f r) :
    ∑ i,Complex.normSq (partAmp a f r i)=1 := by
  unfold partAmp
  have he (i:S):Complex.normSq (if f i=r then a i/(Real.sqrt (partMass a f r):ℂ) else 0)=
      (if f i=r then Complex.normSq (a i) else 0)/partMass a f r := by
    split_ifs <;> simp [Complex.normSq_div,Complex.normSq_ofReal,Real.mul_self_sqrt hr.le]
  simp_rw [he,←Finset.sum_div]
  change partMass a f r/partMass a f r=1
  exact div_self hr.ne'

lemma timedPart_block (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (a:S→ℂ)
    (T:ℝ) (f:S→R) (r:R) (hr:0<partMass a f r) :
    normalizedBlock (timedDensity ν E a T) f r=timedDensity ν E (partAmp a f r) T := by
  ext i j
  simp only [normalizedBlock,timedPart_mass,timedDensity_entry,partAmp]
  by_cases hi:f i=r <;> by_cases hj:f j=r
  · simp only [hi,hj,ite_true,and_self]
    have hd (z:ℂ) (s:ℝ) : conj (z/(s:ℂ))=conj z/(s:ℂ) := by simp
    rw [hd,div_mul_div_comm,←Complex.ofReal_mul,Real.mul_self_sqrt hr.le,div_mul_eq_mul_div]
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]

lemma partAmp_visible (a:S→ℂ) (f:S→R) (r:R) (i:S)
    (hi:partAmp a f r i≠0) : f i=r := by
  by_contra h
  exact hi (if_neg h)

lemma partMass_nonneg (a:S→ℂ) (f:S→R) (r:R) : 0≤partMass a f r :=
  sum_nonneg fun i _=>ite_nonneg (Complex.normSq_nonneg _) le_rfl

lemma partMass_sum (a:S→ℂ) (f:S→R) :
    ∑ r,partMass a f r=∑ i,Complex.normSq (a i) := by
  unfold partMass
  rw [Finset.sum_comm]
  simp

/-- Actual density entropy sandwich on an arbitrary spectral partition:
the within-sector states are exactly the physical timing-law evolution
with each restricted normalized amplitude, not surrogate matrices. -/
theorem timedEntropy_partition (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ)
    (a:S→ℂ) (T:ℝ) (f:S→R) (ha:∑ i,Complex.normSq (a i)=1)
    (hr:∀ r,0<partMass a f r) :
    let innerEntropy:=∑ r,partMass a f r*
      spectralEntropy (timedDensity ν E (partAmp a f r) T)
        (timedDensity_psd ν E (partAmp a f r) T).isHermitian
    innerEntropy≤spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian ∧
    spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian≤
      entropy (partMass a f)+innerEntropy := by
  dsimp only
  have h:=mixed_block_entropy_sandwich (timedDensity ν E a T)
    (timedDensity_psd ν E a T) (timedDensity_trace ν E a T ha) f
      (fun r=>by rw [timedPart_mass]; exact hr r)
  dsimp only at h
  have he (r:R):
      spectralEntropy (normalizedBlock (timedDensity ν E a T) f r)
      (normalizedBlock_psd _ (timedDensity_psd ν E a T) f r (by rw [timedPart_mass]; exact hr r)).isHermitian =
      spectralEntropy (timedDensity ν E (partAmp a f r) T)
        (timedDensity_psd ν E (partAmp a f r) T).isHermitian := by
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,timedPart_block ν E a T f r (hr r)]
  have hw : mixedPartWeight (timedDensity ν E a T) f = partMass a f:=funext (timedPart_mass ν E a T f)
  simpa only [he,hw] using h

#print axioms partAmp_norm
#print axioms timedPart_block
#print axioms partMass_sum
#print axioms timedEntropy_partition
end FractalFiniteInfoEntropy
