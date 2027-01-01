import FractalFiniteInfoEntropyTimingDensity

noncomputable section
open Classical Finset MeasureTheory
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

def entropyError (d:ℕ) (ε:ℝ) : ℝ :=
  2*Real.sqrt ((d:ℝ)^3*ε)+(d:ℝ)^3*ε*(Real.log (d:ℝ)+1)

lemma amp_norm_le_one (a:S→ℂ) (ha:∑ i,Complex.normSq (a i)=1) (i:S) :
    ‖a i‖≤1 := by
  have h:=Finset.single_le_sum (f:=fun i=>Complex.normSq (a i))
    (fun i _=>Complex.normSq_nonneg _) (mem_univ i)
  rw [ha,←Complex.sq_norm] at h
  nlinarith [norm_nonneg (a i)]

lemma dephase_trace (E:S→S) (a:S→ℂ) (ha:∑ i,Complex.normSq (a i)=1) :
    (dephaseDensity E a).trace=1 := by
  simp only [Matrix.trace,Matrix.diag,dephaseDensity,ite_true,Complex.mul_conj,
    ←Complex.ofReal_sum,ha,Complex.ofReal_one]

lemma dephase_psd {L:Type*} [Fintype L] [DecidableEq L] (E:S→L) (a:S→ℂ) :
    (dephaseDensity E a).PosSemidef := by
  rw [←groupDensity]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma groupMass_trace {L:Type*} [Fintype L] [DecidableEq L] (E:S→L) (a:S→ℂ)
    (ha:∑ i,Complex.normSq (a i)=1) :
    (dephaseDensity E a).trace=1 := by
  simp only [Matrix.trace,Matrix.diag,dephaseDensity,ite_true,Complex.mul_conj,
    ←Complex.ofReal_sum,ha,Complex.ofReal_one]

lemma constant_dephase_entropy (a:S→ℂ) (ha:∑ i,Complex.normSq (a i)=1) :
    spectralEntropy (dephaseDensity (fun _ : S=>()) a)
      (dephase_psd (fun _ : S=>()) a).isHermitian=0 := by
  rw [dephase_entropy]
  simp [entropy,groupMass,ha]

/-- The physically observed entropy in a slow spectral sector is
small, provided the actual characteristic kernel is near one for
all visible gaps. -/
theorem timedEntropy_slow (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (a:S→ℂ) (T ε:ℝ) (hε:0≤ε)
    (ha:∑ i,Complex.normSq (a i)=1)
    (hslow:∀ i j,a i≠0→a j≠0→‖timingChar ν (T*(E i-E j))-1‖≤ε) :
    spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian
      ≤ entropyError (Fintype.card S) ε := by
  have he (i j:S):‖timedDensity ν E a T i j-dephaseDensity (fun _ : S=>()) a i j‖≤ε := by
    rw [timedDensity_entry]
    simp only [dephaseDensity,ite_true]
    rw [←mul_sub_one,norm_mul,norm_mul,Complex.norm_conj]
    by_cases hi:a i=0
    · simp [hi,hε]
    by_cases hj:a j=0
    · simp [hj,hε]
    calc
      _≤1*ε:=mul_le_mul
        (by simpa using mul_le_mul (amp_norm_le_one a ha i) (amp_norm_le_one a ha j) (norm_nonneg _) (by norm_num))
        (hslow i j hi hj) (norm_nonneg _) (by norm_num)
      _=ε:=one_mul _
  have hh:=spectral_entropy_error _ _ (timedDensity_psd ν E a T)
    (dephase_psd (fun _ : S=>()) a) (timedDensity_trace ν E a T ha)
    (groupMass_trace (fun _ : S=>()) a ha) ε hε he
  rw [constant_dephase_entropy a ha,sub_zero] at hh
  exact (le_abs_self _).trans hh

/-- Fast sector entropy is close to the exact energy-distribution
Shannon entropy, using real dephasing for all coincident energies. -/
theorem timedEntropy_fast {L:Type*} [Fintype L] [DecidableEq L]
    (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:L→ℝ) (f:S→L) (hf:Function.Injective E) (a:S→ℂ) (T ε:ℝ) (hε:0≤ε)
    (ha:∑ i,Complex.normSq (a i)=1)
    (hfast:∀ i j,a i≠0→a j≠0→f i≠f j→‖timingChar ν (T*(E (f i)-E (f j)))‖≤ε) :
    |spectralEntropy (timedDensity ν (E∘f) a T) (timedDensity_psd ν (E∘f) a T).isHermitian
      -entropy (groupMass f a)|≤entropyError (Fintype.card S) ε := by
  have he (i j:S):‖timedDensity ν (E∘f) a T i j-dephaseDensity f a i j‖≤ε := by
    rw [timedDensity_entry]
    by_cases hfij:f i=f j
    · simp [Function.comp_def,hfij,dephaseDensity,timingChar_zero,hε]
    simp only [Function.comp_def,dephaseDensity,hfij,ite_false,sub_zero,norm_mul,Complex.norm_conj]
    by_cases hi:a i=0
    · simp [hi,hε]
    by_cases hj:a j=0
    · simp [hj,hε]
    calc
      _≤1*ε:=mul_le_mul
        (by simpa using mul_le_mul (amp_norm_le_one a ha i) (amp_norm_le_one a ha j) (norm_nonneg _) (by norm_num))
        (hfast i j hi hj hfij) (norm_nonneg _) (by norm_num)
      _=ε:=one_mul _
  have hh:=spectral_entropy_error _ _ (timedDensity_psd ν (E∘f) a T)
    (dephase_psd f a) (timedDensity_trace ν (E∘f) a T ha)
    (groupMass_trace f a ha) ε hε he
  rw [dephase_entropy] at hh
  exact hh

#print axioms amp_norm_le_one
#print axioms constant_dephase_entropy
#print axioms timedEntropy_slow
#print axioms timedEntropy_fast
end FractalFiniteInfoEntropy
