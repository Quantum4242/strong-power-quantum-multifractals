import FractalTimeEmpiricalPrior
import FractalTimeEmpiricalWeak

/-! Invisible spectral indices may be repaired without affecting the physical
Haar readout law, including all continuous functions on the probability simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset Classical Filter MeasureTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalEmpirical FractalHaar FractalHaarPhysical FractalPhysical FractalCollision
variable {V:Type*} [Fintype V] [DecidableEq V]

lemma wordCoeff_visible (U:Matrix V V ℂ) (x:V) {m:ℕ} (y w:Fin m→V)
    (h:spectralWordCoeff U x y w≠0) (i:Fin m) : U x (w i)≠0 := by
  intro hz
  apply h
  unfold spectralWordCoeff
  exact prod_eq_zero (mem_univ i) (by simp [hz])

theorem actual_time_prior_visible (U:Matrix V V ℂ) (x:V) (E:V→ℝ)
    (hE:∀ i,U x i≠0→E i≠0) (m:ℕ) (y:Fin m→V):
    dephasedPosition U x E m y=∫ g,prob (phaseProb U x E g) y ∂μ E := by
  have h := collision_character_formula (μ E) (energy E)
    (spectralWordCoeff U x y) (pairPhase E) (pairPhase_mul E)
    (pairPhase_norm E) (pairPhase_same E) (pairPhase_sep E) (pairPhase_integrable E)
  rw [←grouped_collision_eq] at h
  have hn (w:Fin m→V) (hw:spectralWordCoeff U x y w≠0):energy E w≠0:=
    prod_ne_zero_iff.mpr fun i _=>hE (w i) (wordCoeff_visible U x y w hw i)
  have hz : zeroAmp (energy E) (spectralWordCoeff U x y)=0 := by
    unfold zeroAmp
    apply sum_eq_zero
    intro w _
    split_ifs with hw
    · by_contra! hh
      exact hn w hh hw
    · rfl
  rw [hz,Complex.normSq_zero,Complex.ofReal_zero,zero_add] at h
  have hread (g:space E):charAmp (energy E) (spectralWordCoeff U x y) (pairPhase E) g=
      ∏ i,phaseSlot U x E g (y i) := by
    unfold charAmp phaseSlot
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro w _
    by_cases hw:spectralWordCoeff U x y w=0
    · rw [show (∏ i,U (y i) (w i)*conj (U x (w i))*(g.2.1 (w i):ℂ)) =
          spectralWordCoeff U x y w * ∏ i,(g.2.1 (w i):ℂ) by rw [spectralWordCoeff,prod_mul_distrib]]
      simp [hw]
    · rw [if_pos (hn w hw),wordChar_coe_prod E g w (hn w hw),spectralWordCoeff,←prod_mul_distrib]
  simp_rw [hread,map_prod Complex.normSq] at h
  change (dephasedPosition U x E m y:ℂ)=∫ g,(prob (phaseProb U x E g) y:ℂ) ∂μ E at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem dephased_visible_congr (U:Matrix V V ℂ) (x:V) (E E':V→ℝ)
    (he:∀ i,U x i≠0→E i=E' i) (m:ℕ) (y:Fin m→V):
    dephasedPosition U x E m y=dephasedPosition U x E' m y := by
  apply Complex.ofReal_injective
  rw [grouped_collision_eq,grouped_collision_eq]
  unfold collision
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  by_cases hw:spectralWordCoeff U x y w=0
  · simp [hw]
  by_cases hv:spectralWordCoeff U x y v=0
  · simp [hv]
  have hW (a:Fin m→V) (ha:spectralWordCoeff U x y a≠0) : energy E a=energy E' a :=
    prod_congr rfl (fun i _=>he _ (wordCoeff_visible U x y a ha i))
  rw [hW w hw,hW v hv]

theorem visible_prior_continuous_congr (U:Matrix V V ℂ) (x:V) (E E':V→ℝ)
    (hE:∀ i,U x i≠0→E i≠0) (he:∀ i,U x i≠0→E i=E' i)
    (hU:Uᴴ*U=1) (hu:∑ i,Complex.normSq (U x i)=1)
    (F:(V→ℝ)→ℝ) (hF:Continuous F):
    (∫ g,F (phaseProb U x E g) ∂μ E) =
      ∫ g,F (phaseProb U x E' g) ∂μ E' := by
  have hE':∀ i,U x i≠0→E' i≠0:=fun i hi=>he i hi ▸ hE i hi
  have hM (m:ℕ) (a:Fin m→V):
      (∫ g,prob (phaseProb U x E g) a ∂μ E)=∫ g,prob (phaseProb U x E' g) a ∂μ E' := by
    rw [←actual_time_prior_visible U x E hE,←actual_time_prior_visible U x E' hE',
      dephased_visible_congr U x E E' he]
  have hp (e:V→ℝ):Continuous (fun g:space e=>phaseProb U x e g):=
    continuous_pi fun i=>phaseProb_cont U x e i
  have hI (e:V→ℝ) (G:(V→ℝ)→ℝ) (hG:Continuous G):Integrable (fun g=>G (phaseProb U x e g)) (μ e):=
    (hG.comp (hp e)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply eq_of_abs_sub_le_all
  intro ε hε
  obtain ⟨m,hm,huniform⟩:=bernstein_uniform F hF (ε/2) (by positivity)
  let G:=bernstein F m
  have hG:Continuous G:=bernstein_cont F m
  have hEq (e:V→ℝ) : (∫ g,G (phaseProb U x e g) ∂μ e)=
      ∑ a:Fin m→V,(∫ g,prob (phaseProb U x e g) a ∂μ e)*F (fun v=>empirical v a) := by
    unfold G bernstein
    rw [integral_finsetSum _]
    · simp_rw [integral_mul_const]
    · intro a _
      apply Continuous.integrable_of_hasCompactSupport
      · apply Continuous.mul
        · change Continuous (fun g:space e=>∏ i:Fin m,phaseProb U x e g (a i))
          exact continuous_finsetProd _ fun i _=>phaseProb_cont U x e (a i)
        · exact continuous_const
      · exact HasCompactSupport.of_compactSpace _
  have hc:(∫ g,G (phaseProb U x E g) ∂μ E)=∫ g,G (phaseProb U x E' g) ∂μ E' := by
    rw [hEq E,hEq E']
    simp_rw [hM]
  have hBound (e:V→ℝ) : |(∫ g,G (phaseProb U x e g) ∂μ e)-(∫ g,F (phaseProb U x e g) ∂μ e)|≤ε/2 := by
    rw [←integral_sub (hI e G hG) (hI e F hF),←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    exact (integral_mono_of_nonneg (Eventually.of_forall fun g=>norm_nonneg _) (integrable_const (ε/2))
      (Eventually.of_forall fun g=>by
        simpa only [Real.norm_eq_abs] using huniform _ (phaseProb_nonneg U x e g) (phaseProb_sum U hU x e g hu))).trans_eq (by simp)
  have ht:=abs_sub_le (∫ g,F (phaseProb U x E g) ∂μ E) (∫ g,G (phaseProb U x E g) ∂μ E)
    (∫ g,F (phaseProb U x E' g) ∂μ E')
  have h1:=hBound E
  rw [abs_sub_comm] at h1
  rw [hc] at h1 ht
  exact ht.trans (by linarith [hBound E'])

#print axioms actual_time_prior_visible
#print axioms dephased_visible_congr
#print axioms visible_prior_continuous_congr
end FractalTimeGrouping
