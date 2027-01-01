import FractalArithmeticPhysical
import FractalTimeLogProfile
import FractalFiniteInfoWordProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
open Finset Classical Filter
open scoped BigOperators ComplexConjugate Matrix Topology
namespace FractalArithmetic
open FractalTimeGrouping FractalTypes FractalCesaro FractalPurity FractalDensitySpectrum FractalWindowKernel FractalEmpirical FractalTimeCLT FractalIIDMoments

theorem groupMass_pred {S L:Type*} [Fintype S] [Fintype L] [DecidableEq L]
    (E:S→L) (a:S→ℂ) (P:L→Prop) [DecidablePred P] :
    (∑ k,if P k then groupMass E a k else 0)=
      ∑ i,if P (E i) then Complex.normSq (a i) else 0 := by
  unfold groupMass
  simp_rw [Finset.ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single (E i)]
  · simp
  · intro l hl h
    simp [Ne.symm h]
  · simp

theorem polynomial_quarter_exp (d:ℕ):
    Tendsto (fun n:ℕ=>((n:ℝ)+1)^d*Real.exp (-Real.sqrt (Real.sqrt n))) atTop (𝓝 0) := by
  let s : ℕ→ℝ := fun n=>Real.sqrt (Real.sqrt n)
  have hs:Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4*d:ℝ) 1 zero_lt_one).comp hs
  have h' := h.const_mul ((2:ℝ)^d)
  simp only [mul_zero] at h'
  apply squeeze_zero' _ _ h'
  · filter_upwards [] with n
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hs0:0≤s n:=Real.sqrt_nonneg _
    have hs4:(s n)^4=(n:ℝ) := by
      dsimp [s]
      calc
        _=(Real.sqrt (Real.sqrt (n:ℝ))^2)^2:=by ring
        _=_:=by rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
    have hn1:1≤(n:ℝ):=by exact_mod_cast hn
    simp only [Function.comp_apply,show (4*d:ℝ)=((4*d:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,pow_mul,hs4]
    rw [←mul_assoc,←mul_pow]
    simp only [neg_one_mul, s]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) _


open FractalFiniteInfo in
theorem geometric_critical_window {V:Type*} [Fintype V] [DecidableEq V]
    (q:ℝ) (hq:1<q) (e:V→ℝ) (he:∀ i,∃ s a,e i=signedPow q s a)
    (b:V→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |e j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (U:(n:ℕ)→Matrix (Fin n→V) (Fin n→V) ℂ) (hU:∀ n,(U n)ᴴ*U n=1) :
    let p := fun i=>Complex.normSq (b i)
    let T := criticalClock p e c s
    let r := fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
    Tendsto (fun n=>∑ x,‖(U n*windowDensity (fun w:Fin n→V=>c n*(∏ i,e (w i))) (wordAmp b) (T n)*(U n)ᴴ) x x-
      (U n*hybridDensity (fun w:Fin n→V=>c n*(∏ i,e (w i))) (wordAmp b)
        (fun w=>T n*|c n*(∏ i,e (w i))|≤Real.exp (-r n))
        (fun w=>Real.exp (r n)≤T n*|c n*(∏ i,e (w i))|)*(U n)ᴴ) x x‖) atTop (𝓝 0) := by
  let p := fun i=>Complex.normSq (b i)
  let T := criticalClock p e c s
  let r := fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
  let shell := fun n=>∑ w:Fin n→V,if Real.exp (-r n)<T n*c n*|(∏ i,e (w i))| ∧
      T n*c n*|(∏ i,e (w i))|<Real.exp (r n) then prob p w else 0
  have het:∀ i,p i≠0→e i≠0:=by
    intro i hi
    obtain ⟨sg,j,hj⟩:=he i
    rw [hj,signedPow]
    have hq0:0<q:=by linarith
    split_ifs <;> simp [ne_of_gt (pow_pos hq0 j)]
  have hshell:Tendsto shell atTop (𝓝 0):=
    critical_shell_mass p e (fun _=>Complex.normSq_nonneg _) hb hvar het c hc s
  have hsqrt:= (Real.continuous_sqrt.continuousAt.tendsto.comp hshell).const_mul 2
  simp only [Real.sqrt_zero,mul_zero,Function.comp_apply] at hsqrt
  have hpoly:= (polynomial_quarter_exp (Fintype.card V)).const_mul (max 2 (2/(1-q⁻¹)))
  simp only [mul_zero] at hpoly
  apply squeeze_zero' _ _ (by simpa using hsqrt.add hpoly)
  · filter_upwards [] with n
    positivity
  · filter_upwards [] with n
    have hclock:0<T n:=Real.exp_pos _
    have hh := geometric_window_threshold q hq e he n (c n) (hc n) (U n) (hU n) (wordAmp b)
      (wordAmp_sum b hb n) (T n) (Real.exp (-r n)) (Real.exp (r n)) hclock (Real.exp_pos _).le (Real.exp_pos _)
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
    simp only [Nat.cast_add,Nat.cast_one,Real.exp_neg]
    rw [show 2 / ((1-q⁻¹)*Real.exp (r n)) =
      (2/(1-q⁻¹))*(Real.exp (r n))⁻¹ by simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]]
    rw [←max_mul_of_nonneg _ _ (inv_nonneg.mpr (Real.exp_pos _).le)]
    dsimp [r]
    ring_nf
    exact le_rfl

#print axioms geometric_critical_window
#print axioms groupMass_pred
#print axioms polynomial_quarter_exp
end FractalArithmetic
