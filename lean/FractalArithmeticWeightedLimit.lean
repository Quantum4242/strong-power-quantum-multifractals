import FractalArithmeticMatveevGeneral
import FractalArithmeticWeightedStability
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate Matrix ContDiff
namespace FractalArithmetic
open FractalInformationBounds FractalTimeGrouping FractalTypes FractalCesaro FractalPurity FractalDensitySpectrum FractalWindowKernel FractalEmpirical FractalTimeCLT FractalIIDMoments FractalFiniteInfo
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {d:ℕ}

def weightedCriticalError (e:Fin d→ℝ) (b:Fin d→ℂ) (c:ℕ→ℝ) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (g:ℝ→ℝ) (n:ℕ):ℝ :=
  let T := criticalClock (fun i=>Complex.normSq (b i)) e c s n
  let r := Real.sqrt (Real.sqrt (n:ℝ))
  let B := U n*groupMatrix (labelOf e n (c n)) (wordAmp b)
  ∑ x,‖sandwichDiag B (kernel Subtype.val (fun z=>weightedKernel g (T*z))) x-
    sandwichDiag B (weightedHybridKernel Subtype.val (fun k=>T*|k.val|≤Real.exp (-r))
        (fun k=>Real.exp r≤T*|k.val|) g) x‖

theorem weightedCriticalError_nonneg (e:Fin d→ℝ) (b:Fin d→ℂ) (c:ℕ→ℝ) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (g:ℝ→ℝ) (n:ℕ):
    0≤weightedCriticalError e b c s U g n := by unfold weightedCriticalError; positivity

variable {K:Type*} [Field K] [NumberField K]

theorem algebraic_smooth_weighted_limit (hd:0<d) (σ:K→+*ℝ) (aE:Fin d→K) (hE:∀ i,aE i≠0)
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |σ (aE j)|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (hU:∀ n,(U n)ᴴ*U n=1)
    (g:ℝ→ℝ) (hgc:HasCompactSupport g) (hgd:ContDiff ℝ ∞ g):
    Tendsto (weightedCriticalError (σ∘aE) b c s U g) atTop (𝓝 0) := by
  let e:=σ∘aE
  let p:=fun i=>Complex.normSq (b i)
  let T:=criticalClock p e c s
  let r:=fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
  let shell := fun n=>∑ w:Fin n→Fin d,if Real.exp (-r n)<T n*c n*|(∏ i,e (w i))| ∧
      T n*c n*|(∏ i,e (w i))|<Real.exp (r n) then prob p w else 0
  let C:=gapConstant σ aE
  have hg:Integrable g:=hgd.continuous.integrable_of_hasCompactSupport hgc
  obtain ⟨Cs,hCs,hslow⟩:=smooth_kernel_slow g hgc hgd.continuous
  obtain ⟨Cf,hCf,hfast⟩:=smooth_kernel_fast g hgc hgd
  let M:=Cs+Cf+1
  have hM:0≤M:=by dsimp [M]; positivity
  have hslow' (z:ℝ):‖weightedKernel g z-weightedKernel g 0‖≤M*|z| :=
    (hslow z).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (abs_nonneg _))
  have hfast' (z:ℝ):|z| *‖weightedKernel g z‖≤2*M:=(hfast z).trans (by dsimp [M]; linarith)
  have het:∀ i,p i≠0→e i≠0:=fun i _ h=>hE i (σ.injective (h.trans (map_zero σ).symm))
  have hshell:Tendsto shell atTop (𝓝 0):=critical_shell_mass p e (fun _=>Complex.normSq_nonneg _) hb hvar het c hc s
  have hsqrt:= ((Real.continuous_sqrt.continuousAt.tendsto.comp hshell).const_mul 2).mul_const (∫ t,|g t|)
  simp only [Real.sqrt_zero,mul_zero,zero_mul,Function.comp_apply] at hsqrt
  have hpoly:=(polynomial_gamma_max C d).const_mul M
  simp only [mul_zero] at hpoly
  apply squeeze_zero' _ _ (by simpa using hsqrt.add hpoly)
  · filter_upwards [] with n
    exact weightedCriticalError_nonneg e b c s U g n
  · filter_upwards [] with n
    have hclock:0<T n:=Real.exp_pos _
    have hgap (k l:productLabel e n (c n)) (hne:k.val≠l.val):
        gamma C n * max |k.val| |l.val|≤|k.val-l.val| := by
      obtain ⟨w,hw,hew⟩:=mem_image.mp k.property
      obtain ⟨v,hv,hev⟩:=mem_image.mp l.property
      rw [←hew,←hev] at hne ⊢
      exact algebraic_relative_gap hd σ aE hE n w v (c n) (hc n) (fun h=>hne (by simpa [e] using congrArg (fun z:ℝ=>c n*z) h))
    let B:=U n*groupMatrix (labelOf e n (c n)) (wordAmp b)
    have hmass := (groupMass_sum (labelOf e n (c n)) (wordAmp b)).trans (wordAmp_sum b hb n)
    have hh := weighted_grouped_threshold B (groupMass (labelOf e n (c n)) (wordAmp b)) Subtype.val
      (T n) (Real.exp (-r n)) (Real.exp (r n)) (gamma C n) M (2*M) g hg
      hclock (Real.exp_pos _).le (Real.exp_pos _) (gamma_pos C n) hM (by positivity) hslow' hfast'
      (groupMass_nonneg _ _) (groupReadout_gram _ (hU n) _ _) hmass hgap
    refine hh.trans ?_
    have hgroup:(∑ k:productLabel e n (c n),if T n*|k.val|≤Real.exp (-r n)∨Real.exp (r n)≤T n*|k.val| then 0
      else groupMass (labelOf e n (c n)) (wordAmp b) k)=shell n := by
      rw [show (∑ k:productLabel e n (c n),if T n*|k.val|≤Real.exp (-r n)∨Real.exp (r n)≤T n*|k.val| then 0
        else groupMass (labelOf e n (c n)) (wordAmp b) k)=
        ∑ k:productLabel e n (c n),if ¬(T n*|k.val|≤Real.exp (-r n)∨Real.exp (r n)≤T n*|k.val|) then
        groupMass (labelOf e n (c n)) (wordAmp b) k else 0 by
          apply sum_congr rfl
          intro k hk
          split_ifs <;> simp_all]
      rw [groupMass_pred]
      simp [shell,labelOf,not_or,not_le,abs_mul,abs_of_pos (hc n),←mul_assoc,wordAmp_normSq,p]
    rw [hgroup]
    have hm : max (2*M*Real.exp (-r n)) ((2*M)/(gamma C n*Real.exp (r n))) =
        M*max (2*Real.exp (-r n)) (2/(gamma C n*Real.exp (r n))) := by
      rw [mul_max_of_nonneg _ _ hM]
      congr 1 <;> ring
    rw [hm]
    have hcard : (Fintype.card (productLabel e n (c n)):ℝ)≤((n:ℝ)+1)^d:=by
      simpa using (show (Fintype.card (productLabel e n (c n)):ℝ) ≤ ((n:ℝ)+1)^Fintype.card (Fin d) by exact_mod_cast productLabel_card e n (c n))
    have hnonneg:0≤M*max (2*Real.exp (-r n)) (2/(gamma C n*Real.exp (r n))):=
      mul_nonneg hM (le_trans (by positivity) (le_max_left _ _))
    have hhcard := mul_le_mul_of_nonneg_right hcard hnonneg
    dsimp [r] at *
    nlinarith

theorem weightedCriticalError_stability (e:Fin d→ℝ) (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (c:ℕ→ℝ) (s:ℝ) (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (hU:∀ n,(U n)ᴴ*U n=1)
    (f g:ℝ→ℝ) (hf:Integrable f) (hg:Integrable g) (n:ℕ) (hn:0<n):
    weightedCriticalError e b c s U f n≤weightedCriticalError e b c s U g n+2*∫ t,|f t-g t| := by
  unfold weightedCriticalError
  let T:=criticalClock (fun i=>Complex.normSq (b i)) e c s n
  let r:=Real.sqrt (Real.sqrt (n:ℝ))
  let B:=U n*groupMatrix (labelOf e n (c n)) (wordAmp b)
  have hr:0<r:=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have hdisj (k:productLabel e n (c n)):¬(T*|k.val|≤Real.exp (-r)∧Real.exp r≤T*|k.val|):=by
    intro h
    exact (not_le_of_gt (Real.exp_lt_exp.mpr (by linarith : -r<r))) (h.2.trans h.1)
  exact weighted_error_stable B (groupMass (labelOf e n (c n)) (wordAmp b)) Subtype.val
    Subtype.val_injective T (fun k=>T*|k.val|≤Real.exp (-r)) (fun k=>Real.exp r≤T*|k.val|) hdisj
    (groupMass_nonneg _ _) (groupReadout_gram _ (hU n) _ _)
    ((groupMass_sum _ _).trans (wordAmp_sum b hb n)) f g hf hg

theorem algebraic_weighted_limit (hd:0<d) (σ:K→+*ℝ) (aE:Fin d→K) (hE:∀ i,aE i≠0)
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |σ (aE j)|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (hU:∀ n,(U n)ᴴ*U n=1)
    (f:ℝ→ℝ) (hf:Integrable f):
    Tendsto (weightedCriticalError (σ∘aE) b c s U f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g,hgc,hgd,hg,hfg⟩:=smooth_l1_approx f hf (ε/4) (by positivity)
  have h:=algebraic_smooth_weighted_limit hd σ aE hE b hb hvar c hc s U hU g hgc hgd
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N,hN⟩:=h (ε/2) (by positivity)
  refine ⟨max N 1,fun n hn=>?_⟩
  have hsmall:=hN n ((le_max_left _ _).trans hn)
  have hstab:=weightedCriticalError_stability (σ∘aE) b hb c s U hU f g hf hg n (by omega)
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (weightedCriticalError_nonneg _ _ _ _ _ _ _)] at hsmall ⊢
  linarith

#print axioms algebraic_smooth_weighted_limit
#print axioms weightedCriticalError_stability
#print axioms algebraic_weighted_limit
end FractalArithmetic
