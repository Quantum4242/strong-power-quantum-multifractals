import FractalFiniteInfoRenyiPhysicalAC
import FractalFiniteInfoEntropyWordGrouping
set_option maxHeartbeats 1000000
noncomputable section
open Classical Finset
open scoped BigOperators Matrix ComplexConjugate
namespace FractalFiniteInfoEntropy
open FractalPurity FractalDensitySpectrum FractalDensityMarginals FractalCesaro FractalPhysical FractalIIDMoments
variable {S R J I:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype I] [DecidableEq I] [Nonempty I]

lemma amplitude_grouped (f:R→J) (e:J→ℝ) (b:R→ℂ) (t:ℝ):
    amplitude (e∘f) (weights b) t=amplitude e (weights (groupedAmp f b)) t:=by
  unfold amplitude
  rw [←sum_fiberwise univ f (fun i=>weights b i * phase ((e∘f) i) t)]
  apply sum_congr rfl
  intro j _
  have he:(∑ i∈univ.filter (fun i=>f i=j),weights b i*phase ((e∘f) i) t)=
    ∑ i∈univ.filter (fun i=>f i=j),weights b i*phase (e j) t:=by
    apply sum_congr rfl
    intro i hi
    rw [Function.comp_apply,(mem_filter.mp hi).2]
  rw [he,←sum_mul]
  congr 1
  simp_rw [weights,Complex.mul_conj,groupedAmp_mass,groupMass,sum_filter,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma reduced_group_right (E:S→ℝ) (f:R→J) (F:J→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ):
    reduced E (F∘f) a b t=reduced E F a (groupedAmp f b) t:=by
  ext i j
  rw [reduced_entry,reduced_entry]
  exact congrArg (fun z=>a i*conj (a j)*z) (amplitude_grouped f (fun x=>(E i-E j)*F x) b t)

theorem pureMoment_group_both (f:S→I) (g:R→J) (E:I→ℝ) (F:J→ℝ)
    (a:S→ℂ) (b:R→ℂ) (t α:ℝ) (hα:0<α):
    pureMoment (E∘f) (F∘g) a b t α=pureMoment E F (groupedAmp f a) (groupedAmp g b) t α:=by
  have hright:∀ (c:S→ℂ),pureMoment (E∘f) (F∘g) c b t α=
    pureMoment (E∘f) F c (groupedAmp g b) t α:=by
    intro c
    unfold pureMoment
    rw [←rootMoment_charpoly,←rootMoment_charpoly,reduced_group_right]
  rw [hright,pureMoment_swap (E∘f) F _ _ _ _ hα]
  unfold pureMoment
  rw [←rootMoment_charpoly,reduced_group_right,rootMoment_charpoly]
  exact pureMoment_swap F E (groupedAmp g b) (groupedAmp f a) t α hα

theorem pureEntropy_group_both (f:S→I) (g:R→J) (E:I→ℝ) (F:J→ℝ)
    (a:S→ℂ) (b:R→ℂ) (t:ℝ):
    pureEntropy (E∘f) (F∘g) a b t=pureEntropy E F (groupedAmp f a) (groupedAmp g b) t:=by
  have hright:∀ (c:S→ℂ),pureEntropy (E∘f) (F∘g) c b t=
    pureEntropy (E∘f) F c (groupedAmp g b) t:=by
    intro c
    unfold pureEntropy
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,reduced_group_right]
  rw [hright,pureEntropy_swap (E∘f) F]
  unfold pureEntropy
  rw [←rootEntropy_charpoly,reduced_group_right,rootEntropy_charpoly]
  exact pureEntropy_swap F E (groupedAmp g b) (groupedAmp f a) t

variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V]
local instance (E:V→ℝ) (m:ℕ):Nonempty (wordLevels E m):=⟨label (energy E) (fun _=>Classical.choice (inferInstance:Nonempty V))⟩

theorem pureRenyi_word_grouped (E:V→ℝ) (b:V→ℂ) (m n:ℕ) (t α:ℝ) (hα:0<α):
    pureRenyi (energy (K:=Fin m) E) (energy (K:=Fin n) E) (wordAmp b) (wordAmp b) t α=
    pureRenyi (wordLevelEnergy E m) (wordLevelEnergy E n) (wordLevelAmp E b m) (wordLevelAmp E b n) t α:=by
  unfold pureRenyi
  change Real.log (pureMoment _ _ _ _ _ α)/(1-α)=Real.log (pureMoment _ _ _ _ _ α)/(1-α)
  exact congrArg (fun x:ℝ=>Real.log x/(1-α)) (pureMoment_group_both (label (energy (K:=Fin m) E)) (label (energy (K:=Fin n) E)) (wordLevelEnergy E m) (wordLevelEnergy E n) (wordAmp b) (wordAmp b) t α hα)

theorem pureEntropy_word_grouped (E:V→ℝ) (b:V→ℂ) (m n:ℕ) (t:ℝ):
    pureEntropy (energy (K:=Fin m) E) (energy (K:=Fin n) E) (wordAmp b) (wordAmp b) t=
    pureEntropy (wordLevelEnergy E m) (wordLevelEnergy E n) (wordLevelAmp E b m) (wordLevelAmp E b n) t:=by
  exact pureEntropy_group_both (label (energy (K:=Fin m) E)) (label (energy (K:=Fin n) E)) (wordLevelEnergy E m) (wordLevelEnergy E n) (wordAmp b) (wordAmp b) t
#print axioms pureRenyi_word_grouped
#print axioms pureEntropy_word_grouped
end FractalFiniteInfoEntropy
