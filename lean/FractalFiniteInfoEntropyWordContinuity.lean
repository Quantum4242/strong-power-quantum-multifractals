import FractalFiniteInfoEntropyVisibleQMI

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V]

lemma wordQMI_grouped (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:V→ℝ) (b:V→ℂ)
    (a c:ℕ) (T:ℝ) (hb:∑ i,Complex.normSq (b i)=1):
    observedQMI ν (energy (K:=Fin a) E) (energy (K:=Fin c) E) (wordAmp b) (wordAmp b) T=
      observedQMI ν (wordLevelEnergy E a) (wordLevelEnergy E c) (wordLevelAmp E b a) (wordLevelAmp E b c) T := by
  exact grouped_observedQMI ν (label (energy (K:=Fin a) E)) (label (energy (K:=Fin c) E))
    (wordLevelEnergy E a) (wordLevelEnergy E c) (wordAmp b) (wordAmp b) T
    (wordAmp_sum b hb a) (wordAmp_sum b hb c)

theorem wordQMI_commonMass (μ ν κ:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) (E:V→ℝ) (b:V→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (a c:ℕ) (T:ℝ):
    letI :=binaryClock_prob μ ν δ hδ hδ1
    letI :=binaryClock_prob μ κ δ hδ hδ1
    |observedQMI (binaryClock μ ν δ) (energy (K:=Fin a) E) (energy (K:=Fin c) E) (wordAmp b) (wordAmp b) T-
      observedQMI (binaryClock μ κ δ) (energy (K:=Fin a) E) (energy (K:=Fin c) E) (wordAmp b) (wordAmp b) T|≤
      3*entropy (binaryWeight δ)+2*δ*(Real.log (Fintype.card (wordLevels E a):ℝ)+Real.log (Fintype.card (wordLevels E c):ℝ)) := by
  letI :=binaryClock_prob μ ν δ hδ hδ1
  letI :=binaryClock_prob μ κ δ hδ hδ1
  letI : Nonempty (wordLevels E a) := ⟨label (energy E) (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  letI : Nonempty (wordLevels E c) := ⟨label (energy E) (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  rw [wordQMI_grouped _ E b a c T hb,wordQMI_grouped _ E b a c T hb]
  exact observedQMI_commonMass μ ν κ δ hδ hδ1 (wordLevelEnergy E a) (wordLevelEnergy E c)
    (wordLevelAmp E b a) (wordLevelAmp E b c) T (wordLevelAmp_norm E b a hb) (wordLevelAmp_norm E b c hb)

theorem wordQMI_commonMass_log (μ ν κ:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1) (E:V→ℝ) (b:V→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (A B:ℕ→ℕ) (hA:∀ n,A n≤n) (hB:∀ n,B n≤n) (T:ℕ→ℝ):
    letI :=binaryClock_prob μ ν δ hδ hδ1
    letI :=binaryClock_prob μ κ δ hδ hδ1
    ∀ᶠ n:ℕ in atTop,|observedQMI (binaryClock μ ν δ) (energy (K:=Fin (A n)) E) (energy (K:=Fin (B n)) E)
      (wordAmp b) (wordAmp b) (T n)/Real.log n-
      observedQMI (binaryClock μ κ δ) (energy (K:=Fin (A n)) E) (energy (K:=Fin (B n)) E)
      (wordAmp b) (wordAmp b) (T n)/Real.log n|≤
      3*entropy (binaryWeight δ)/Real.log n+8*δ*Fintype.card V := by
  letI :=binaryClock_prob μ ν δ hδ hδ1
  letI :=binaryClock_prob μ κ δ hδ hδ1
  filter_upwards [eventually_ge_atTop 2,wordLevel_logcard E A hA,wordLevel_logcard E B hB] with n hn ha hc
  have hlog:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1<n))
  have H:=wordQMI_commonMass μ ν κ δ hδ hδ1 E b hb (A n) (B n) (T n)
  rw [←sub_div,abs_div,abs_of_pos hlog]
  apply (div_le_div_of_nonneg_right H hlog.le).trans
  simp only [add_div,mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hc) (show 0≤2*δ by positivity)]

#print axioms wordQMI_commonMass
#print axioms wordQMI_commonMass_log
end FractalFiniteInfoEntropy
