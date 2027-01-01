import FractalFiniteInfoEntropyMarginalClock

noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R K : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Nonempty R] [Fintype K] [DecidableEq K]

lemma partAmp_weight (b:R→ℂ) (f:R→K) (r:K) (j:R) (hr:0<partMass b f r) :
    partMass b f r * Complex.normSq (partAmp b f r j)=
      if f j=r then Complex.normSq (b j) else 0 := by
  unfold partAmp
  by_cases hj:f j=r
  · simp only [hj,ite_true,Complex.normSq_div,Complex.normSq_ofReal,Real.mul_self_sqrt hr.le]
    field_simp
  · simp [hj]

theorem left_bins_mixture (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) (f:R→K) (hr:∀ r,0<partMass b f r) :
    leftReduction (timedJoint ν E F a b T)=
      ∑ r,(partMass b f r:ℂ) • leftReduction (timedJoint ν E F a (partAmp b f r) T) := by
  simp_rw [timedLeft_mixture]
  ext i k
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [←mul_assoc,←Complex.ofReal_mul,partAmp_weight b f _ j (hr _)]
  rw [Finset.sum_eq_single (f j)]
  · simp
  · intro r _ h
    simp [Ne.symm h]
  · simp

theorem left_bins_entropy (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) (f:R→K) (hr:∀ r,0<partMass b f r)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1) :
    let innerEntropy:=∑ r,partMass b f r*
      spectralEntropy (leftReduction (timedJoint ν E F a (partAmp b f r) T))
        (timedLeft_psd ν E F a (partAmp b f r) T).isHermitian
    innerEntropy≤spectralEntropy (leftReduction (timedJoint ν E F a b T))
        (timedLeft_psd ν E F a b T).isHermitian ∧
    spectralEntropy (leftReduction (timedJoint ν E F a b T))
        (timedLeft_psd ν E F a b T).isHermitian≤entropy (partMass b f)+innerEntropy := by
  dsimp only
  let A:=fun r=>leftReduction (timedJoint ν E F a (partAmp b f r) T)
  let h:=fun r=>timedLeft_psd ν E F a (partAmp b f r) T
  let hm:(∑ r,(partMass b f r:ℂ) • A r).IsHermitian:=by
    rw [←left_bins_mixture ν E F a b T f hr]
    exact (timedLeft_psd ν E F a b T).isHermitian
  have he : spectralEntropy (∑ r,(partMass b f r:ℂ) • A r) hm=
      spectralEntropy (leftReduction (timedJoint ν E F a b T))
        (timedLeft_psd ν E F a b T).isHermitian:=by
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,←left_bins_mixture ν E F a b T f hr]
  have hl:=ensemble_entropy_lower A h (partMass b f) (fun r=>(hr r).le)
    ((partMass_sum b f).trans hb) hm
  have hu:=ensemble_entropy_upper A (fun r=>(h r).isHermitian) (partMass b f) (fun r=>(hr r).le)
    (fun r=>(h r).eigenvalues_nonneg) (fun r=>timedLeft_trace ν E F a (partAmp b f r) T ha (partAmp_norm b f r (hr r))) hm
  rw [he] at hl hu
  exact ⟨hl,hu⟩

#print axioms partAmp_weight
#print axioms left_bins_mixture
#print axioms left_bins_entropy
end FractalFiniteInfoEntropy
