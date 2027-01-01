import FractalTimeEmpiricalMoments
import FractalHaarPhysical

/-! The already constructed common Haar character model gives the exact
latent probability law for the time-crossover's unitary U and E. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalEmpirical FractalHaar FractalHaarPhysical FractalPhysical FractalCollision
open FractalDensitySpectrum FractalWindowKernel
variable {V:Type*} [Fintype V] [DecidableEq V]

def phaseSlot (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (g:space E) (y:V):ℂ :=
  ∑ i,U y i*conj (U x i)*(g.2.1 i:ℂ)

def phaseProb (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (g:space E) (y:V):ℝ :=
  Complex.normSq (phaseSlot U x E g y)

lemma phaseProb_nonneg (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (g:space E) (y:V):
    0≤phaseProb U x E g y := Complex.normSq_nonneg _

lemma phaseProb_sum (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (g:space E)
    (hu:∑ i,Complex.normSq (U x i)=1):
    ∑ y,phaseProb U x E g y=1 := by
  have hh:=wave_normSq_sum U (fun _=>1) (show Uᴴ*U=Matrix.diagonal (fun _:V=>(1:ℂ)) by rw [hU,Matrix.diagonal_one])
    (fun i=>conj (U x i)*(g.2.1 i:ℂ))
  have he (y:V):wave U (fun i=>conj (U x i)*(g.2.1 i:ℂ)) y=phaseSlot U x E g y := by
    unfold wave phaseSlot
    exact sum_congr rfl (fun i _=>by ring)
  simp_rw [he,one_mul,Complex.normSq_mul,Complex.normSq_conj,Circle.normSq_coe,mul_one] at hh
  exact hh.trans hu

lemma phaseProb_cont (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (y:V):
    Continuous (fun g:space E=>phaseProb U x E g y) := by
  unfold phaseProb phaseSlot
  apply Complex.continuous_normSq.comp
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact continuous_subtype_val.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

def spectralWordCoeff (U:Matrix V V ℂ) (x:V) {m:ℕ} (y w:Fin m→V) : ℂ :=
  ∏ i,U (y i) (w i)*conj (U x (w i))

lemma grouped_coeff_collision {S L:Type*} [Fintype S] [Fintype L] (e:S→ℝ)
    (f:S→L) (h:∀ i j,f i=f j ↔ e i=e j) (a:S→ℂ):
    ((∑ l:L,Complex.normSq (∑ i:S,if f i=l then a i else 0)):ℂ)=collision e a := by
  unfold collision
  simp_rw [←Complex.mul_conj,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (f w)]
  · by_cases he:f w=f v
    · have hh: e w=e v:=(h w v).mp he
      simp [he,hh]
    · have hh:e w≠e v:=fun hh=>he ((h w v).mpr hh)
      simp [he,hh,Ne.symm he]
  · intro l' _ hne
    simp [Ne.symm hne]
  · simp

lemma grouped_collision_eq (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (m:ℕ) (y:Fin m→V):
    (dephasedPosition U x E m y:ℂ) = collision (energy E) (spectralWordCoeff U x y) := by
  let f:=energyLabelOf E m
  have he (w v:Fin m→V):f w=f v ↔ energy E w=energy E v := Subtype.ext_iff
  have hh := grouped_coeff_collision (energy E) f he (spectralWordCoeff U x y)
  rw [←hh]
  rw [←Complex.ofReal_sum]
  congr 1
  unfold dephasedPosition sectorProb
  simp only [if_true,wordGroup_entry]
  apply sum_congr rfl
  intro l _
  congr 1
  unfold coherentWord spectralWordCoeff
  have hi : @Pi.instFintype (Fin m) (fun _=>V) (Classical.decEq _) _ _ =
    (inferInstance : Fintype (Fin m→V)):=Subsingleton.elim _ _
  have hi' := congrArg (@Finset.univ (Fin m→V)) hi
  rw [hi']
  apply sum_congr rfl
  intro w _
  have hf:f w=l ↔ (∏ i,E (w i))=l.val := Subtype.ext_iff
  simp [hf]

theorem actual_time_prior (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (hE:∀ i,E i≠0)
    (m:ℕ) (y:Fin m→V):
    dephasedPosition U x E m y=∫ g,prob (phaseProb U x E g) y ∂μ E := by
  have h := collision_character_formula (μ E) (energy E)
    (spectralWordCoeff U x y) (pairPhase E) (pairPhase_mul E)
    (pairPhase_norm E) (pairPhase_same E) (pairPhase_sep E) (pairPhase_integrable E)
  rw [←grouped_collision_eq] at h
  have hn (w:Fin m→V):energy E w≠0:=prod_ne_zero_iff.mpr fun i _=>hE (w i)
  have hz : zeroAmp (energy E) (spectralWordCoeff U x y)=0 := by
    unfold zeroAmp
    simp [hn]
  rw [hz,Complex.normSq_zero,Complex.ofReal_zero,zero_add] at h
  have hread (g:space E):charAmp (energy E) (spectralWordCoeff U x y) (pairPhase E) g=
      ∏ i,phaseSlot U x E g (y i) := by
    unfold charAmp
    simp only [if_pos (hn _)]
    simp_rw [wordChar_coe_prod E g _ (hn _),spectralWordCoeff,←prod_mul_distrib]
    unfold phaseSlot
    exact (Fintype.prod_sum (fun k i=>U (y k) i*conj (U x i)*(g.2.1 i:ℂ))).symm
  simp_rw [hread,map_prod Complex.normSq] at h
  change (dephasedPosition U x E m y:ℂ)=∫ g,(prob (phaseProb U x E g) y:ℂ) ∂μ E at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

#print axioms phaseProb_sum
#print axioms grouped_collision_eq
#print axioms actual_time_prior
end FractalTimeGrouping
