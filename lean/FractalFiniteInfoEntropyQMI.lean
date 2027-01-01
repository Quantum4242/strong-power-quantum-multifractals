import FractalFiniteInfoEntropyBinScale

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R L M : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

lemma groupedClock_eq (ν:Measure ℝ) (f:R→M) (F:M→ℝ) (b:R→ℂ) :
    marginalClock ν (F∘f) b=marginalClock ν F (groupedAmp f b) := by
  unfold marginalClock
  simp_rw [groupedAmp_mass,groupMass,Function.comp_apply]
  rw [←Finset.sum_fiberwise univ f (fun j=>ENNReal.ofReal (Complex.normSq (b j)) • dilateClock ν (F (f j)))]
  apply sum_congr rfl
  intro k _
  have he : (∑ j∈univ.filter (fun j=>f j=k),ENNReal.ofReal (Complex.normSq (b j)) • dilateClock ν (F (f j))) =
      ∑ j∈univ.filter (fun j=>f j=k),ENNReal.ofReal (Complex.normSq (b j)) • dilateClock ν (F k) := by
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  rw [he,←Finset.sum_smul,←ENNReal.ofReal_sum_of_nonneg (fun j _=>Complex.normSq_nonneg _),Finset.sum_filter]

lemma groupedProduct_mass (f:S→L) (g:R→M) (a:S→ℂ) (b:R→ℂ) (z:L×M) :
    groupMass (fun w:S×R=>(f w.1,g w.2)) (productAmp a b) z =
      groupMass f a z.1*groupMass g b z.2 := by
  simp only [groupMass,Fintype.sum_prod_type,productAmp,Complex.normSq_mul,Prod.mk.injEq]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rcases z with ⟨l,m⟩
  by_cases hi:f i=l <;> by_cases hj:g j=m <;> simp [hi,hj]

lemma groupedProduct_amp (f:S→L) (g:R→M) (a:S→ℂ) (b:R→ℂ) :
    groupedAmp (fun w:S×R=>(f w.1,g w.2)) (productAmp a b) =
      productAmp (groupedAmp f a) (groupedAmp g b) := by
  funext z
  unfold groupedAmp
  change (Real.sqrt (groupMass (fun w:S×R=>(f w.1,g w.2)) (productAmp a b) z):ℂ) = (Real.sqrt (groupMass f a z.1):ℂ)*(Real.sqrt (groupMass g b z.2):ℂ)
  rw [groupedProduct_mass f g a b,Real.sqrt_mul,Complex.ofReal_mul]
  exact sum_nonneg fun i _=>ite_nonneg (Complex.normSq_nonneg _) le_rfl

/-- Exact finite-window QMI is invariant under grouping both spectral
factors, retaining all cross-product equal-energy coincidences. -/
theorem grouped_observedQMI (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (f:S→L) (g:R→M) (E:L→ℝ) (F:M→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1) :
    observedQMI ν (E∘f) (F∘g) a b T =
      observedQMI ν E F (groupedAmp f a) (groupedAmp g b) T := by
  unfold observedQMI
  have hleft :
      spectralEntropy (leftReduction (timedJoint ν (E∘f) (F∘g) a b T))
        (timedLeft_psd ν (E∘f) (F∘g) a b T).isHermitian =
      spectralEntropy (leftReduction (timedJoint ν E F (groupedAmp f a) (groupedAmp g b) T))
        (timedLeft_psd ν E F (groupedAmp f a) (groupedAmp g b) T).isHermitian := by
    let μ:=marginalClock ν (F∘g) b
    letI := marginalClock_prob ν (F∘g) b hb
    have h:=grouped_timedEntropy μ f a E T
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,timedLeft_clock,timedLeft_clock,←groupedClock_eq]
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly] at h
    exact h
  have hright :
      spectralEntropy (rightReduction (timedJoint ν (E∘f) (F∘g) a b T))
        (timedRight_psd ν (E∘f) (F∘g) a b T).isHermitian =
      spectralEntropy (rightReduction (timedJoint ν E F (groupedAmp f a) (groupedAmp g b) T))
        (timedRight_psd ν E F (groupedAmp f a) (groupedAmp g b) T).isHermitian := by
    let μ:=marginalClock ν (E∘f) a
    letI := marginalClock_prob ν (E∘f) a ha
    have h:=grouped_timedEntropy μ g b F T
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,timedRight_clock,timedRight_clock,←groupedClock_eq]
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly] at h
    exact h
  have hjoint :
      spectralEntropy (timedJoint ν (E∘f) (F∘g) a b T)
        (timedJoint_psd ν (E∘f) (F∘g) a b T).isHermitian =
      spectralEntropy (timedJoint ν E F (groupedAmp f a) (groupedAmp g b) T)
        (timedJoint_psd ν E F (groupedAmp f a) (groupedAmp g b) T).isHermitian := by
    have h:=grouped_timedEntropy ν (fun w:S×R=>(f w.1,g w.2)) (productAmp a b) (productEnergy E F) T
    rw [groupedProduct_amp f g a b] at h
    exact h
  rw [hleft,hright,hjoint]

/-- Actual QMI normalized log limit combines the three entropy limits
without any supplementary arithmetic or quantum premise. -/
theorem observedQMI_log_limit {I J:ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
    [∀ n,Fintype (J n)] [∀ n,DecidableEq (J n)]
    (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→I n→ℝ) (F:(n:ℕ)→J n→ℝ) (a:(n:ℕ)→I n→ℂ) (b:(n:ℕ)→J n→ℂ)
    (T:ℕ→ℝ) (p q r:ℝ)
    (hA:Tendsto (fun n=>spectralEntropy (leftReduction (timedJoint ν (E n) (F n) (a n) (b n) (T n)))
      (timedLeft_psd ν (E n) (F n) (a n) (b n) (T n)).isHermitian/Real.log n) atTop (𝓝 p))
    (hB:Tendsto (fun n=>spectralEntropy (rightReduction (timedJoint ν (E n) (F n) (a n) (b n) (T n)))
      (timedRight_psd ν (E n) (F n) (a n) (b n) (T n)).isHermitian/Real.log n) atTop (𝓝 q))
    (hJ:Tendsto (fun n=>spectralEntropy (timedJoint ν (E n) (F n) (a n) (b n) (T n))
      (timedJoint_psd ν (E n) (F n) (a n) (b n) (T n)).isHermitian/Real.log n) atTop (𝓝 r)) :
    Tendsto (fun n=>observedQMI ν (E n) (F n) (a n) (b n) (T n)/Real.log n) atTop (𝓝 (p+q-r)) := by
  simpa only [observedQMI,sub_div,add_div] using (hA.add hB).sub hJ

#print axioms groupedClock_eq
#print axioms groupedProduct_amp
#print axioms grouped_observedQMI
#print axioms observedQMI_log_limit
end FractalFiniteInfoEntropy
