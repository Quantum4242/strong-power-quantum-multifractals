import FractalFiniteInfoEntropyWordScale
import FractalCut

noncomputable section
open Classical Finset Set MeasureTheory Filter
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V]

lemma append_energy (E:V→ℝ) (m n:ℕ) (u:(Fin m→V)×(Fin n→V)) :
    productEnergy (energy E) (energy E) u=energy E ((Fin.appendEquiv m n) u) := by
  change _ = ∏ i,E (Fin.append u.1 u.2 i)
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

lemma append_amp (b:V→ℂ) (m n:ℕ) (u:(Fin m→V)×(Fin n→V)) :
    productAmp (wordAmp b) (wordAmp b) u=wordAmp b ((Fin.appendEquiv m n) u) := by
  change _ = ∏ i,b (Fin.append u.1 u.2 i)
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

lemma cut_groupAmp (E:V→ℝ) (b:V→ℂ) (m n:ℕ) :
    groupedAmp (fun u:(Fin m→V)×(Fin n→V)=>label (energy (K:=Fin (m+n)) E) ((Fin.appendEquiv m n) u))
      (productAmp (wordAmp b) (wordAmp b))=wordLevelAmp E b (m+n) := by
  funext i
  unfold groupedAmp wordLevelAmp groupMass
  congr 2
  unfold groupMass
  rw [←(Fin.appendEquiv m n).sum_comp (fun w:Fin (m+n)→V=>
    if label (energy E) w=i then Complex.normSq (wordAmp b w) else 0)]
  apply sum_congr rfl
  intro u _
  rw [append_amp]

theorem wordJoint_entropy (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:V→ℝ) (b:V→ℂ)
    (m n:ℕ) (T:ℝ) :
    spectralEntropy (timedJoint ν (energy (K:=Fin m) E) (energy (K:=Fin n) E) (wordAmp b) (wordAmp b) T)
      (timedJoint_psd ν (energy (K:=Fin m) E) (energy (K:=Fin n) E) (wordAmp b) (wordAmp b) T).isHermitian =
    spectralEntropy (timedDensity ν (wordLevelEnergy E (m+n)) (wordLevelAmp E b (m+n)) T)
      (timedDensity_psd ν (wordLevelEnergy E (m+n)) (wordLevelAmp E b (m+n)) T).isHermitian := by
  let f:=fun u:(Fin m→V)×(Fin n→V)=>label (energy (K:=Fin (m+n)) E) ((Fin.appendEquiv m n) u)
  have hE : wordLevelEnergy E (m+n)∘f=productEnergy (energy (K:=Fin m) E) (energy (K:=Fin n) E):=by
    funext u
    exact (append_energy E m n u).symm
  have h:=grouped_timedEntropy ν f (productAmp (wordAmp b) (wordAmp b)) (wordLevelEnergy E (m+n)) T
  rw [hE,show groupedAmp f (productAmp (wordAmp b) (wordAmp b))=wordLevelAmp E b (m+n) from cut_groupAmp E b m n] at h
  exact h

theorem wordLeft_entropy (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:V→ℝ) (b:V→ℂ)
    (m n:ℕ) (T:ℝ) (hb:∑ i,Complex.normSq (b i)=1) :
    spectralEntropy (leftReduction (timedJoint ν (energy (K:=Fin m) E) (energy (K:=Fin n) E) (wordAmp b) (wordAmp b) T))
      (timedLeft_psd ν (energy (K:=Fin m) E) (energy (K:=Fin n) E) (wordAmp b) (wordAmp b) T).isHermitian =
    spectralEntropy (leftReduction (timedJoint ν (wordLevelEnergy E m) (wordLevelEnergy E n) (wordLevelAmp E b m) (wordLevelAmp E b n) T))
      (timedLeft_psd ν (wordLevelEnergy E m) (wordLevelEnergy E n) (wordLevelAmp E b m) (wordLevelAmp E b n) T).isHermitian := by
  let μ:=marginalClock ν (energy (K:=Fin n) E) (wordAmp b)
  letI:=marginalClock_prob ν (energy (K:=Fin n) E) (wordAmp b) (wordAmp_sum b hb n)
  have h:=grouped_timedEntropy μ (label (energy (K:=Fin m) E)) (wordAmp b) (wordLevelEnergy E m) T
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,timedLeft_clock,timedLeft_clock]
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly] at h
  have hμ : μ=marginalClock ν (wordLevelEnergy E n) (wordLevelAmp E b n):=
    groupedClock_eq ν (label (energy (K:=Fin n) E)) (wordLevelEnergy E n) (wordAmp b)
  rw [←hμ]
  exact h

#print axioms cut_groupAmp
#print axioms wordJoint_entropy
#print axioms wordLeft_entropy
end FractalFiniteInfoEntropy
