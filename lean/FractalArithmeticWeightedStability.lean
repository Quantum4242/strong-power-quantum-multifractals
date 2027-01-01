import FractalArithmeticWeightedBound
noncomputable section
open Finset Classical MeasureTheory
open scoped BigOperators ComplexConjugate Matrix
namespace FractalTimeGrouping
open FractalCesaro FractalWindowKernel
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {X L:Type*} [Fintype X] [Fintype L] [DecidableEq L]

theorem weightedKernel_zero (g:ℝ→ℝ): weightedKernel g 0=(∫ t,g t:ℝ) := by
  unfold weightedKernel
  simp [phase,integral_complex_ofReal]

def hybridProb (B:Matrix X L ℂ) (P Q:L→Prop) [DecidablePred P] [DecidablePred Q] (x:X):ℝ :=
  Complex.normSq (wave B (fun k=>if P k then 1 else 0) x)+∑ k,if Q k then Complex.normSq (B x k) else 0

theorem hybridProb_nonneg (B:Matrix X L ℂ) (P Q:L→Prop) [DecidablePred P] [DecidablePred Q] (x:X):
    0≤hybridProb B P Q x := by
  unfold hybridProb
  exact add_nonneg (Complex.normSq_nonneg _) (sum_nonneg fun k _=>by split_ifs <;> simp [Complex.normSq_nonneg])

theorem hybridProb_mass (B:Matrix X L ℂ) (p:L→ℝ) (P Q:L→Prop) [DecidablePred P] [DecidablePred Q]
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (hd:∀ k,¬(P k∧Q k)) :
    ∑ x,hybridProb B P Q x≤1 := by
  unfold hybridProb
  rw [sum_add_distrib,wave_normSq_sum B p hgram,sum_comm]
  have hb (k:L):∑ x,Complex.normSq (B x k)=p k:=by
    have hh:=wave_normSq_sum B p hgram (fun j=>if j=k then (1:ℂ) else 0)
    have he (x:X):wave B (fun j=>if j=k then (1:ℂ) else 0) x=B x k:=by unfold wave; simp [mul_ite]
    simp_rw [he] at hh
    simpa [apply_ite,mul_ite] using hh
  simp_rw [sum_ite_irrel, hb]
  rw [←sum_add_distrib,←hs]
  apply sum_le_sum
  intro k hk
  by_cases hP:P k <;> by_cases hQ:Q k <;> simp_all

theorem hybridProb_readout (B:Matrix X L ℂ) (e:L→ℝ) (he:Function.Injective e)
    (P Q:L→Prop) [DecidablePred P] [DecidablePred Q] (hd:∀ k,¬(P k∧Q k)) (g:ℝ→ℝ) (x:X):
    sandwichDiag B (weightedHybridKernel e P Q g) x=
      ((∫ t,g t:ℝ):ℂ)*(hybridProb B P Q x:ℂ) := by
  rw [sandwichDiag_sum]
  unfold weightedHybridKernel hybridProb
  simp_rw [weightedKernel_zero]
  rw [Complex.ofReal_add,Complex.ofReal_sum,mul_add,Finset.mul_sum,←Complex.mul_conj,wave,map_sum,
      Finset.sum_mul,Finset.mul_sum]
  have hh : (∑ k,∑ l,B x k*conj (B x l)*
      (if (P k∧P l)∨(Q k∧Q l∧e k=e l) then ((∫ t,g t:ℝ):ℂ) else 0))=
      (∑ k,∑ l, if P k∧P l then ((∫ t,g t:ℝ):ℂ)*(B x k*conj (B x l)) else 0)+
      (∑ k,∑ l, if Q k∧k=l then ((∫ t,g t:ℝ):ℂ)*(B x k*conj (B x l)) else 0) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro l hl
    simp only [he.eq_iff]
    by_cases hkP:P k <;> by_cases hlP:P l <;> by_cases hkQ:Q k <;> by_cases hlQ:Q l <;> by_cases eq:k=l <;> simp_all <;> ring
  rw [hh]
  congr 1
  · apply sum_congr rfl
    intro k hk
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl
    intro l hl
    by_cases hkP:P k <;> by_cases hlP:P l <;> simp [hkP,hlP] <;> ring
  · apply sum_congr rfl
    intro k hk
    rw [sum_eq_single k]
    · by_cases hQ:Q k <;> simp [hQ,Complex.mul_conj]
    · intro l hl hne
      simp [Ne.symm hne]
    · simp

/-- Uniformly in dimension, both the full density readout and the hybrid
density readout are stable under L1 changes of the clock density. -/
theorem weighted_error_stable (B:Matrix X L ℂ) (p:L→ℝ) (e:L→ℝ) (he:Function.Injective e)
    (T:ℝ) (P Q:L→Prop) [DecidablePred P] [DecidablePred Q] (hd:∀ k,¬(P k∧Q k))
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (f g:ℝ→ℝ) (hf:Integrable f) (hg:Integrable g):
    (∑ x,‖sandwichDiag B (kernel e (fun z=>weightedKernel f (T*z))) x-
        sandwichDiag B (weightedHybridKernel e P Q f) x‖)≤
    (∑ x,‖sandwichDiag B (kernel e (fun z=>weightedKernel g (T*z))) x-
        sandwichDiag B (weightedHybridKernel e P Q g) x‖)+2*∫ t,|f t-g t| := by
  have hf1 : kernel e (fun z=>weightedKernel f (T*z))=weightedMaskedKernel e (fun _=>True) T f := by
    ext k l; simp [kernel,weightedMaskedKernel]
  have hg1 : kernel e (fun z=>weightedKernel g (T*z))=weightedMaskedKernel e (fun _=>True) T g := by
    ext k l; simp [kernel,weightedMaskedKernel]
  have hfull : ∑ x,‖sandwichDiag B (kernel e (fun z=>weightedKernel f (T*z))) x-
      sandwichDiag B (kernel e (fun z=>weightedKernel g (T*z))) x‖ ≤ ∫ t,|f t-g t| := by
    rw [hf1,hg1]
    simp_rw [←weighted_masked_exact _ _ _ _ _ hf,←weighted_masked_exact _ _ _ _ _ hg,
      ←Complex.ofReal_mul,integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply weighted_readout_l1 _ f g (fun _ _=>Complex.normSq_nonneg _)
    · intro t
      unfold maskedWave
      rw [wave_normSq_sum B p hgram]
      simp [←Complex.sq_norm,phase_norm,hs]
    · exact masked_prob_integrable B p hp hgram hs _ (fun _=>True) f hf
    · exact masked_prob_integrable B p hp hgram hs _ (fun _=>True) g hg
  have hhyb : ∑ x,‖sandwichDiag B (weightedHybridKernel e P Q f) x-
      sandwichDiag B (weightedHybridKernel e P Q g) x‖ ≤ ∫ t,|f t-g t| := by
    simp_rw [hybridProb_readout B e he P Q hd,←sub_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hybridProb_nonneg B P Q _)]
    rw [←mul_sum]
    calc
      _≤|(∫ t,f t)-(∫ t,g t)| *1:=mul_le_mul_of_nonneg_left (hybridProb_mass B p P Q hp hgram hs hd) (abs_nonneg _)
      _≤_:=by rw [mul_one,←integral_sub hf hg]; simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f:=fun t=>f t-g t))
  calc
    _≤∑ x,(‖sandwichDiag B (kernel e (fun z=>weightedKernel g (T*z))) x-
          sandwichDiag B (weightedHybridKernel e P Q g) x‖+
      (‖sandwichDiag B (kernel e (fun z=>weightedKernel f (T*z))) x-
          sandwichDiag B (kernel e (fun z=>weightedKernel g (T*z))) x‖+
      ‖sandwichDiag B (weightedHybridKernel e P Q f) x-sandwichDiag B (weightedHybridKernel e P Q g) x‖)):=by
      apply sum_le_sum
      intro x hx
      have h:=norm_sub_le_norm_sub_add_norm_sub
        (sandwichDiag B (kernel e (fun z=>weightedKernel f (T*z))) x)
        (sandwichDiag B (kernel e (fun z=>weightedKernel g (T*z))) x)
        (sandwichDiag B (weightedHybridKernel e P Q f) x)
      have h' := norm_sub_le_norm_sub_add_norm_sub
        (sandwichDiag B (kernel e (fun z=>weightedKernel g (T*z))) x)
        (sandwichDiag B (weightedHybridKernel e P Q g) x)
        (sandwichDiag B (weightedHybridKernel e P Q f) x)
      rw [norm_sub_rev (sandwichDiag B (weightedHybridKernel e P Q g) x) (sandwichDiag B (weightedHybridKernel e P Q f) x)] at h'
      linarith
    _≤_:=by rw [sum_add_distrib,sum_add_distrib]; linarith

#print axioms hybridProb_readout
#print axioms weighted_error_stable
end FractalTimeGrouping
