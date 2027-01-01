import FractalArithmeticMatveev
import FractalArithmeticGroupedPoly
noncomputable section
open Finset Classical Filter
open scoped BigOperators ComplexConjugate Matrix Topology
namespace FractalArithmetic
open FractalTimeGrouping FractalTypes FractalCesaro FractalPurity FractalDensitySpectrum FractalWindowKernel FractalEmpirical FractalTimeCLT FractalIIDMoments
variable {K:Type*} [Field K] [NumberField K] {d:ℕ}
open FractalFiniteInfo in
theorem algebraic_critical_window (hd:0<d) (σ:K→+*ℝ) (aE:Fin d→K) (hE:∀ i,aE i≠0)
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |σ (aE j)|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (hU:∀ n,(U n)ᴴ*U n=1) :
    let p := fun i=>Complex.normSq (b i)
    let T := criticalClock p (σ∘aE) c s
    let r := fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
    Tendsto (fun n=>∑ x,‖(U n*windowDensity (fun w:Fin n→Fin d=>c n*(∏ i,σ (aE (w i)))) (wordAmp b) (T n)*(U n)ᴴ) x x-
      (U n*hybridDensity (fun w:Fin n→Fin d=>c n*(∏ i,σ (aE (w i)))) (wordAmp b)
        (fun w=>T n*|c n*(∏ i,σ (aE (w i)))|≤Real.exp (-r n))
        (fun w=>Real.exp (r n)≤T n*|c n*(∏ i,σ (aE (w i)))|)*(U n)ᴴ) x x‖) atTop (𝓝 0) := by
  let p := fun i=>Complex.normSq (b i)
  let T := criticalClock p (σ∘aE) c s
  let r := fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
  let shell := fun n=>∑ w:Fin n→Fin d,if Real.exp (-r n)<T n*c n*|(∏ i,σ (aE (w i)))| ∧
      T n*c n*|(∏ i,σ (aE (w i)))|<Real.exp (r n) then prob p w else 0
  let e := σ∘aE
  let C := gapConstant σ aE
  have het:∀ i,p i≠0→e i≠0:=fun i _ h=>hE i (σ.injective (h.trans (map_zero σ).symm))
  have hshell:Tendsto shell atTop (𝓝 0):=
    critical_shell_mass p (σ∘aE) (fun _=>Complex.normSq_nonneg _) hb hvar het c hc s
  have hsqrt:= (Real.continuous_sqrt.continuousAt.tendsto.comp hshell).const_mul 2
  simp only [Real.sqrt_zero,mul_zero,Function.comp_apply] at hsqrt
  have hpoly:= polynomial_gamma_max C d
  apply squeeze_zero' _ _ (by simpa using hsqrt.add hpoly)
  · filter_upwards [] with n
    positivity
  · filter_upwards [] with n
    have hclock:0<T n:=Real.exp_pos _
    have hgap (k l:productLabel e n (c n)) (hne:k.val≠l.val):
        gamma C n * max |k.val| |l.val|≤|k.val-l.val| := by
      obtain ⟨w,hw,hew⟩:=mem_image.mp k.property
      obtain ⟨v,hv,hev⟩:=mem_image.mp l.property
      rw [←hew,←hev] at hne ⊢
      exact algebraic_relative_gap hd σ aE hE n w v (c n) (hc n) (fun h=>hne (by simpa [e] using congrArg (fun z:ℝ=>c n*z) h))
    have hh := actual_grouped_threshold (U n) (hU n) (labelOf e n (c n)) (wordAmp b) Subtype.val
      (T n) (Real.exp (-r n)) (Real.exp (r n)) (gamma C n) hclock (Real.exp_pos _).le (Real.exp_pos _)
      (gamma_pos C n) (wordAmp_sum b hb n) hgap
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
      simp [shell,e,labelOf,not_or,not_le,abs_mul,abs_of_pos (hc n),←mul_assoc,wordAmp_normSq,p]
    rw [hgroup]
    gcongr
    simpa using (show (Fintype.card (productLabel e n (c n)):ℝ) ≤ ((n:ℝ)+1)^Fintype.card (Fin d) by exact_mod_cast productLabel_card e n (c n))

#print axioms algebraic_critical_window
end FractalArithmetic
