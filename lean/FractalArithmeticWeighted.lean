import FractalTimeLawMoments
noncomputable section
open Finset Classical MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate Matrix
namespace FractalTimeGrouping
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open FractalCesaro FractalWindowKernel
variable {X L:Type*} [Fintype X] [Fintype L] [DecidableEq L]

theorem integrable_weighted_cont (g:ℝ→ℝ) (hg:Integrable g) (f:ℝ→ℂ)
    (hf:Continuous f) (C:ℝ) (h:∀ t,‖f t‖≤C):
    Integrable (fun t=>(g t:ℂ)*f t) := by
  apply (hg.norm.mul_const C).mono'
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul hf.aestronglyMeasurable
  · filter_upwards [] with t
    simp only [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)

theorem weighted_phase_int (g:ℝ→ℝ) (hg:Integrable g) (u:ℝ) (a:ℂ) :
    Integrable (fun t=>(g t:ℂ)*(a*phase u t)) := by
  apply integrable_weighted_cont g hg _ ((continuous_const.mul (continuous_phase u))) ‖a‖
  intro t
  simp [norm_mul,phase_norm]

def weightedMaskedKernel (e:L→ℝ) (P:L→Prop) [DecidablePred P] (T:ℝ) (g:ℝ→ℝ):Matrix L L ℂ :=
  fun k l=>if P k∧P l then weightedKernel g (T*(e k-e l)) else 0

theorem weighted_masked_exact (B:Matrix X L ℂ) (e:L→ℝ) (P:L→Prop) [DecidablePred P]
    (T:ℝ) (g:ℝ→ℝ) (hg:Integrable g) (x:X):
    (∫ t, (g t:ℂ)*(Complex.normSq (maskedWave B (fun k=>T*e k) P t x):ℂ)) =
      sandwichDiag B (weightedMaskedKernel e P T g) x := by
  simp_rw [maskedWave_expand,Finset.mul_sum]
  rw [integral_finsetSum]
  · rw [sandwichDiag_sum]
    apply sum_congr rfl
    intro k hk
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro l hl
      by_cases h:P k∧P l
      · simp only [weightedMaskedKernel,if_pos h]
        unfold weightedKernel
        rw [←integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with t
        rw [←mul_sub]
        ring
      · simp [weightedMaskedKernel,if_neg h]
    · intro l hl
      by_cases h:P k∧P l
      · simp only [if_pos h]
        exact weighted_phase_int g hg _ _
      · simp [if_neg h]
  · intro k hk
    apply integrable_finsetSum
    intro l hl
    by_cases h:P k∧P l
    · simp only [if_pos h]
      exact weighted_phase_int g hg _ _
    · simp [h]

theorem masked_normSq_bound (B:Matrix X L ℂ) (p:L→ℝ)
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (e:L→ℝ) (P:L→Prop) [DecidablePred P] (t:ℝ):
    ∑ x,Complex.normSq (maskedWave B e P t x)≤1 := by
  unfold maskedWave
  rw [wave_normSq_sum B p hgram]
  calc
    _≤∑ k,p k:=by
      apply sum_le_sum
      intro k hk
      by_cases h:P k
      · simp [h,←Complex.sq_norm,phase_norm]
      · simp [h,hp]
    _=1:=hs

theorem masked_prob_integrable (B:Matrix X L ℂ) (p:L→ℝ)
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (e:L→ℝ) (P:L→Prop) [DecidablePred P] (g:ℝ→ℝ) (hg:Integrable g) (x:X):
    Integrable (fun t=>g t*Complex.normSq (maskedWave B e P t x)) := by
  apply hg.norm.mono'
  · exact hg.aestronglyMeasurable.mul ((Complex.continuous_normSq.comp (maskedWave_continuous B e P x)).aestronglyMeasurable)
  · filter_upwards [] with t
    have hb := (Finset.single_le_sum (f:=fun y:X=>Complex.normSq (maskedWave B e P t y))
      (fun _ _=>Complex.normSq_nonneg _) (mem_univ x)).trans (masked_normSq_bound B p hp hgram hs e P t)
    rw [norm_mul,Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left hb (norm_nonneg (g t))

theorem weighted_difference_l1 (u v:ℝ→X→ℝ) (g:ℝ→ℝ) (hg:Integrable g)
    (hu:∀ x,Integrable (fun t=>g t*u t x)) (hv:∀ x,Integrable (fun t=>g t*v t x))
    (C:ℝ) (h:∀ t,∑ x,|u t x-v t x|≤C):
    ∑ x,|(∫ t,g t*u t x)-(∫ t,g t*v t x)|≤ C*∫ t,|g t| := by
  have hi (x:X):Integrable (fun t=>g t*(u t x-v t x)):=by
    convert (hu x).sub (hv x) using 1
    funext t
    simp only [Pi.sub_apply,mul_sub]
  have hj (x:X):Integrable (fun t=>|g t| * |u t x-v t x|):=by simpa only [abs_mul] using (hi x).abs
  calc
    _=∑ x,|∫ t,g t*(u t x-v t x)|:=by simp_rw [mul_sub,integral_sub (hu _) (hv _)]
    _≤∑ x,∫ t,|g t| * |u t x-v t x|:=by
      apply sum_le_sum
      intro x hx
      simpa only [Real.norm_eq_abs,abs_mul] using (norm_integral_le_integral_norm (f:=fun t=>g t*(u t x-v t x)))
    _=∫ t,∑ x,|g t| * |u t x-v t x|:=by rw [integral_finsetSum]; exact fun x _=>hj x
    _≤∫ t,C*|g t|:=by
      apply integral_mono (integrable_finsetSum _ fun x _=>hj x) (hg.abs.const_mul C)
      intro t
      change (∑ x, |g t| * |u t x-v t x|) ≤ C*|g t|
      rw [←mul_sum,mul_comm C]
      exact mul_le_mul_of_nonneg_left (h t) (abs_nonneg _)
    _=_:=integral_const_mul _ _

theorem weighted_shell_l1 (B:Matrix X L ℂ) (p:L→ℝ) (e:L→ℝ) (T:ℝ)
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (P:L→Prop) [DecidablePred P] (g:ℝ→ℝ) (hg:Integrable g):
    (∑ x,‖sandwichDiag B (kernel e (fun u=>weightedKernel g (T*u))) x-
          sandwichDiag B (weightedMaskedKernel e P T g) x‖)≤
      (2*Real.sqrt (∑ k,if P k then 0 else p k))*∫ t,|g t| := by
  have he : kernel e (fun u=>weightedKernel g (T*u))=weightedMaskedKernel e (fun _=>True) T g := by
    ext k l
    simp [kernel,weightedMaskedKernel]
  rw [he]
  simp_rw [←weighted_masked_exact _ _ _ _ _ hg,←Complex.ofReal_mul,integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply weighted_difference_l1 _ _ g hg
  · exact masked_prob_integrable B p hp hgram hs (fun k=>T*e k) (fun _=>True) g hg
  · exact masked_prob_integrable B p hp hgram hs (fun k=>T*e k) P g hg
  · intro t
    simp only [maskedWave,if_true]
    exact remove_shell_l1 B p hp hgram hs P (fun k=>phase (T*e k) t)
      (fun k=>by rw [←Complex.sq_norm,phase_norm]; norm_num)

#print axioms weighted_masked_exact
#print axioms weighted_shell_l1
end FractalTimeGrouping
