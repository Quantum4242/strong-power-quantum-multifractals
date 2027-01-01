import FractalFiniteInfoEntropyTimedBlocks

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped ComplexOrder Matrix ComplexConjugate BigOperators Topology
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

lemma timedEntropy_nonneg (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (a:S→ℂ)
    (T:ℝ) (ha:∑ i,Complex.normSq (a i)=1) :
    0≤spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian := by
  let ρ:=timedDensity ν E a T
  let h:=timedDensity_psd ν E a T
  have hs:=eigenvalues_sum_one _ h.isHermitian (timedDensity_trace ν E a T ha)
  exact entropy_nonneg _ h.eigenvalues_nonneg (fun i=>by
    rw [←hs]
    exact single_le_sum (fun j _=>h.eigenvalues_nonneg j) (mem_univ i))

lemma timedEntropy_le_log (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (a:S→ℂ)
    (T:ℝ) (ha:∑ i,Complex.normSq (a i)=1) :
    spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian ≤
      Real.log (Fintype.card S:ℝ) :=
  entropy_le_log_card _ (timedDensity_psd ν E a T).eigenvalues_nonneg
    (eigenvalues_sum_one _ _ (timedDensity_trace ν E a T ha))

/-- Finite-window entropy is the mass-weighted fast-sector spectral
entropy up to an explicit slow/shell/error budget. Labels 0,1,2 mean
slow, fast, shell, respectively. No asymptotic quantum premise is used. -/
theorem timedEntropy_three_sector (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ)
    (a:S→ℂ) (T ε:ℝ) (f:S→Fin 3) (ha:∑ i,Complex.normSq (a i)=1)
    (hr:∀ r,0<partMass a f r) (hε:0≤ε) (hE:Function.Injective E)
    (hslow:∀ i j,f i=0→f j=0→‖timingChar ν (T*(E i-E j))-1‖≤ε)
    (hfast:∀ i j,f i=1→f j=1→i≠j→‖timingChar ν (T*(E i-E j))‖≤ε) :
    let Hfast:=partMass a f 1*entropy (fun i=>Complex.normSq (partAmp a f 1 i))
    let H:=spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian
    |H-Hfast| ≤ Real.log 3+partMass a f 2*Real.log (Fintype.card S:ℝ)+
      entropyError (Fintype.card S) ε := by
  dsimp only
  let p:=partMass a f
  let h:=fun r=>spectralEntropy (timedDensity ν E (partAmp a f r) T)
    (timedDensity_psd ν E (partAmp a f r) T).isHermitian
  let v:=entropy (fun i=>Complex.normSq (partAmp a f 1 i))
  have hn (r:Fin 3):∑ i,Complex.normSq (partAmp a f r i)=1:=partAmp_norm a f r (hr r)
  have hslow' : h 0≤entropyError (Fintype.card S) ε :=
    timedEntropy_slow ν E _ T ε hε (hn 0)
      (fun i j hi hj=>hslow i j (partAmp_visible _ _ _ _ hi) (partAmp_visible _ _ _ _ hj))
  have hfast' : |h 1-v|≤entropyError (Fintype.card S) ε := by
    have h:=timedEntropy_fast ν E id hE (partAmp a f 1) T ε hε (hn 1)
      (fun i j hi hj hij=>hfast i j (partAmp_visible _ _ _ _ hi) (partAmp_visible _ _ _ _ hj) hij)
    have he : groupMass id (partAmp a f 1)=fun i=>Complex.normSq (partAmp a f 1 i) := by
      funext i
      simp [groupMass]
    rw [he] at h
    exact h
  have hshell : h 2≤Real.log (Fintype.card S:ℝ):=timedEntropy_le_log ν E _ T (hn 2)
  have hpos (r:Fin 3):0≤h r:=timedEntropy_nonneg ν E _ T (hn r)
  have hp (r:Fin 3):0≤p r:=partMass_nonneg a f r
  have hs : ∑ r,p r=1 := (partMass_sum a f).trans ha
  have hflag : entropy p≤Real.log 3 := by simpa using entropy_le_log_card p hp hs
  have hs' : p 0+p 1+p 2=1 := by simpa [Fin.sum_univ_succ,add_assoc] using hs
  have hpe : p 0+p 1≤1 := by linarith [hp 2]
  have hpe' : p 1≤1 := by linarith [hp 2,hp 0]
  have hsand:=timedEntropy_partition ν E a T f ha hr
  dsimp only at hsand
  change (∑ r,p r*h r)≤_ ∧ _≤entropy p+∑ r,p r*h r at hsand
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hsand
  change p 0*h 0+(p 1*h 1+p 2*h 2)≤_ ∧ _≤entropy p+(p 0*h 0+(p 1*h 1+p 2*h 2)) at hsand
  have hEpos : 0≤entropyError (Fintype.card S) ε := by
    unfold entropyError
    have hl : 0≤Real.log (Fintype.card S:ℝ):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    positivity
  rw [abs_le]
  change -(Real.log 3+p 2*Real.log (Fintype.card S:ℝ)+entropyError (Fintype.card S) ε)≤spectralEntropy _ _-p 1*v ∧ spectralEntropy _ _-p 1*v≤Real.log 3+p 2*Real.log (Fintype.card S:ℝ)+entropyError (Fintype.card S) ε
  rw [abs_le] at hfast'
  have hlow:=mul_le_mul_of_nonneg_left hfast'.1 (hp 1)
  have hhigh:=mul_le_mul_of_nonneg_left hfast'.2 (hp 1)
  have hslowb:=mul_le_mul_of_nonneg_left hslow' (hp 0)
  have hshellb:=mul_le_mul_of_nonneg_left hshell (hp 2)
  have hle:=mul_le_mul_of_nonneg_right hpe hEpos
  have hle':=mul_le_mul_of_nonneg_right hpe' hEpos
  have hc:0≤Real.log (Fintype.card S:ℝ):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h3:0≤Real.log 3:=Real.log_nonneg (by norm_num)
  exact ⟨by nlinarith [mul_nonneg (hp 0) (hpos 0),mul_nonneg (hp 2) (hpos 2),
      mul_nonneg (hp 2) hc,hsand.1],
    by nlinarith [hsand.2,hflag]⟩

#print axioms timedEntropy_nonneg
#print axioms timedEntropy_le_log
#print axioms timedEntropy_three_sector
end FractalFiniteInfoEntropy
