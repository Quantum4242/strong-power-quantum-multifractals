import FractalDensitySpectrum
import FractalC4Gap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Exact finite-window Fourier filter and a dimension-independent
weighted error bound for coherent slow and dephased fast energies.
The errors are for the actual uniform time observation. -/
noncomputable section
open Finset Classical MeasureTheory
open scoped BigOperators Matrix ComplexConjugate Interval
namespace FractalWindowKernel
open FractalCesaro FractalPurity FractalDensitySpectrum

theorem phase_sub_one_le (g t:ℝ) : ‖phase g t - 1‖ ≤ |g*t| := by
  unfold phase
  rw [mul_assoc,←Complex.ofReal_mul]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=g*t))

theorem norm_filter_le_one (g T:ℝ) (hT:0<T) :
    ‖avg (phase g) T‖ ≤ 1 := by
  rw [avg,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hT.le]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=phase g) (a:=0) (b:=T) (C:=1) (fun t _=>le_of_eq (phase_norm g t))
  rw [sub_zero,abs_of_pos hT,one_mul] at h
  calc
    _ ≤ T⁻¹*T := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hT.le)
    _ = 1 := inv_mul_cancel₀ hT.ne'

theorem norm_filter_fast (g T:ℝ) (hT:0<T) (hg:g≠0) :
    ‖avg (phase g) T‖ ≤ 2/(T*|g|) := by
  rw [avg,integral_phase g T hg,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg hT.le,norm_div,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
  have hb : ‖phase g T-1‖ ≤ 2 := by
    calc
      _ ≤ ‖phase g T‖+ ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [phase_norm,norm_one]; norm_num
  calc
    _ ≤ T⁻¹*(2/|g|) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hb (abs_nonneg _)) (inv_nonneg.mpr hT.le)
    _ = _ := by ring

theorem filter_zero (T:ℝ) (hT:0<T) : avg (phase 0) T=1 := by
  simp [avg,phase,intervalIntegral.integral_const,Complex.real_smul,
    Complex.ofReal_ne_zero.mpr hT.ne']

theorem norm_filter_slow (g T:ℝ) (hT:0<T) :
    ‖avg (phase g) T-1‖ ≤ T*|g| := by
  have he : avg (phase g) T-1 = (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, (phase g t-1) := by
    rw [intervalIntegral.integral_sub ((continuous_phase g).intervalIntegrable 0 T)
      ((continuous_const : Continuous (fun _ : ℝ => (1:ℂ))).intervalIntegrable 0 T),intervalIntegral.integral_const]
    simp only [sub_zero,Complex.real_smul, mul_one, avg,mul_sub]
    rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne')]
  rw [he,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hT.le]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t=>phase g t-1) (a:=0) (b:=T) (C:=T*|g|) (by
    intro t ht
    rw [Set.uIoc_of_le hT.le] at ht
    calc
      _ ≤ |g*t| := phase_sub_one_le g t
      _ = |g| * t := by rw [abs_mul,abs_of_nonneg ht.1.le]
      _ ≤ T*|g| := by rw [mul_comm T]; exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg g))
  rw [sub_zero,abs_of_pos hT] at h
  calc
    _ ≤ T⁻¹*((T*|g|)*T) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hT.le)
    _ = _ := by field_simp

variable {S:Type*} [Fintype S] [DecidableEq S]

def windowDensity (E:S→ℝ) (a:S→ℂ) (T:ℝ) : Matrix S S ℂ :=
  fun i j=>avg (fun t=>(a i*phase (E i) t)*conj (a j*phase (E j) t)) T

theorem windowDensity_entry (E:S→ℝ) (a:S→ℂ) (T:ℝ) (i j:S) :
    windowDensity E a T i j = (a i*conj (a j))*avg (phase (E i-E j)) T := by
  unfold windowDensity
  have he (t:ℝ) : (a i*phase (E i) t)*conj (a j*phase (E j) t)=
    (a i*conj (a j))*phase (E i-E j) t := by
    rw [map_mul,←phase_sub]
    ring
  simp_rw [he,avg_constMul]

/-- Retain the entire slow block coherently and retain only equal-energy
terms in the fast block. Shell entries are discarded. -/
def hybridDensity (E:S→ℝ) (a:S→ℂ) (L F:S→Prop)
    [DecidablePred L] [DecidablePred F] : Matrix S S ℂ :=
  fun i j=>if (L i ∧ L j) ∨ (F i ∧ F j ∧ E i=E j) then a i*conj (a j) else 0

def wmass (a:S→ℂ) (i:S) := Complex.normSq (a i)

theorem wmass_nonneg (a:S→ℂ) (i:S) : 0≤wmass a i := Complex.normSq_nonneg _


set_option linter.unusedSectionVars false in
theorem weighted_error (E:S→ℝ) (a:S→ℂ) (T:ℝ) (L F:S→Prop)
    [DecidablePred L] [DecidablePred F] (hT:0<T)
    (δ ε:ℝ) (hδ:0≤δ) (hε:0≤ε)
    (hclass:∀ i j,E i=E j → (L i↔L j))
    (hslow:∀ i,L i→T*|E i|≤δ/2)
    (hfast:∀ i j,(F i∨F j) → E i≠E j → 2/(T*|E i-E j|)≤ε)
    (i j:S) :
    Complex.normSq (windowDensity E a T i j-hybridDensity E a L F i j)
      ≤ wmass a i*wmass a j *
        (if (L i∨F i) ∧ (L j∨F j) then (max δ ε)^2 else 1) := by
  rw [windowDensity_entry,hybridDensity]
  let g:=E i-E j
  let c:=a i*conj (a j)
  have hc:Complex.normSq c=wmass a i*wmass a j := by
    simp [c,wmass,Complex.normSq_mul,Complex.normSq_conj]
  have hn:0≤wmass a i*wmass a j:=mul_nonneg (wmass_nonneg _ _) (wmass_nonneg _ _)
  have hmax:0≤max δ ε:=le_trans hδ (le_max_left _ _)
  have hsq (z:ℂ) (b:ℝ) (hb:0≤b) (hz:‖z‖≤b) :
      Complex.normSq z≤b^2 := by
    rw [←Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  change Complex.normSq (c*avg (phase g) T -
      (if (L i ∧ L j) ∨ (F i ∧ F j ∧ E i=E j) then c else 0))≤_
  by_cases hret:(L i∨F i)∧(L j∨F j)
  · rw [if_pos hret]
    by_cases hll:L i∧L j
    · rw [if_pos (Or.inl hll),←mul_sub_one,Complex.normSq_mul,hc]
      apply mul_le_mul_of_nonneg_left _ hn
      apply hsq _ _ hmax
      calc
        _≤T*|g|:=norm_filter_slow g T hT
        _≤T*(|E i|+|E j|):=mul_le_mul_of_nonneg_left (abs_sub _ _) hT.le
        _≤δ:=by rw [mul_add]; linarith [hslow i hll.1,hslow j hll.2]
        _≤_:=le_max_left _ _
    · by_cases he:E i=E j
      · have hni:¬L i:=fun hi=>hll ⟨hi,(hclass i j he).mp hi⟩
        have hnj:¬L j:=fun hj=>hll ⟨(hclass i j he).mpr hj,hj⟩
        have hfi:F i:=hret.1.resolve_left hni
        have hfj:F j:=hret.2.resolve_left hnj
        rw [if_pos (Or.inr ⟨hfi,hfj,he⟩),show g=0 by exact sub_eq_zero.mpr he,
          filter_zero T hT,mul_one,sub_self,Complex.normSq_zero]
        positivity
      · have hf:F i∨F j:=by tauto
        have hcnd:¬((L i∧L j)∨(F i∧F j∧E i=E j)):=by tauto
        rw [if_neg hcnd,sub_zero,Complex.normSq_mul,hc]
        apply mul_le_mul_of_nonneg_left _ hn
        apply hsq _ _ hmax
        exact (norm_filter_fast g T hT (sub_ne_zero.mpr he)).trans
          ((hfast i j hf he).trans (le_max_right _ _))
  · rw [if_neg hret]
    have hcnd:¬((L i∧L j)∨(F i∧F j∧E i=E j)):=by tauto
    rw [if_neg hcnd,sub_zero,Complex.normSq_mul,hc]
    apply mul_le_mul_of_nonneg_left _ hn
    simpa using hsq _ 1 zero_le_one (norm_filter_le_one g T hT)

/-- Exact mass decomposition gives an error estimate that does not grow
with the number of spectral words. It is a squared Hilbert--Schmidt bound. -/
theorem window_hybrid_error (E:S→ℝ) (a:S→ℂ) (T:ℝ) (L F:S→Prop)
    [DecidablePred L] [DecidablePred F] (hT:0<T)
    (δ ε:ℝ) (hδ:0≤δ) (hε:0≤ε)
    (hclass:∀ i j,E i=E j → (L i↔L j))
    (hslow:∀ i,L i→T*|E i|≤δ/2)
    (hfast:∀ i j,(F i∨F j) → E i≠E j → 2/(T*|E i-E j|)≤ε)
    (ha:∑ i,wmass a i=1) :
    (∑ i,∑ j,Complex.normSq (windowDensity E a T i j-hybridDensity E a L F i j))
      ≤ (max δ ε)^2+2*(∑ i,if L i∨F i then 0 else wmass a i) := by
  let q:S→ℝ:=fun i=>if L i∨F i then 0 else wmass a i
  have hq:∀ i,0≤q i:=by intro i; unfold q; split_ifs <;> simp [wmass_nonneg]
  have hpoint (i j:S) :
      Complex.normSq (windowDensity E a T i j-hybridDensity E a L F i j) ≤
        wmass a i*wmass a j*(max δ ε)^2 + q i*wmass a j + wmass a i*q j := by
    apply (weighted_error E a T L F hT δ ε hδ hε hclass hslow hfast i j).trans
    by_cases hi:L i∨F i <;> by_cases hj:L j∨F j <;>
      simp only [hi,hj,true_and,false_and,and_false,if_true,if_false,q,mul_zero,zero_mul,add_zero] <;>
      nlinarith [wmass_nonneg a i,wmass_nonneg a j,
        mul_nonneg (wmass_nonneg a i) (wmass_nonneg a j),
        mul_nonneg (mul_nonneg (wmass_nonneg a i) (wmass_nonneg a j)) (sq_nonneg (max δ ε))]
  calc
    _≤(∑ i,∑ j,(wmass a i*wmass a j*(max δ ε)^2 + q i*wmass a j + wmass a i*q j)) :=
      sum_le_sum fun i _=>sum_le_sum fun j _=>hpoint i j
    _=_:=by
      simp only [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,ha,one_mul,mul_one]
      unfold q
      ring

/-- Threshold version: only a relative energy gap hypothesis is required.
The formula explicitly identifies the discarded spectral shell. -/
theorem threshold_window_error (E:S→ℝ) (a:S→ℂ) (T u v c:ℝ)
    (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c)
    (hgap:∀ i j,E i≠E j→c*max |E i| |E j|≤|E i-E j|)
    (ha:∑ i,wmass a i=1) :
    (∑ i,∑ j,Complex.normSq (windowDensity E a T i j-
      hybridDensity E a (fun i=>T*|E i|≤u) (fun i=>v≤T*|E i|) i j))
      ≤ (max (2*u) (2/(c*v)))^2+
        2*(∑ i,if T*|E i|≤u ∨ v≤T*|E i| then 0 else wmass a i) := by
  apply window_hybrid_error E a T (fun i=>T*|E i|≤u) (fun i=>v≤T*|E i|) hT
      (2*u) (2/(c*v)) (by positivity) (by positivity) _ _ _ ha
  · intro i j he
    rw [he]
  · intro i hi
    linarith
  · intro i j hf he
    have hh:=hgap i j he
    have hm:v≤T*max |E i| |E j|:=by
      rcases hf with hi|hj
      · exact hi.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hT.le)
      · exact hj.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le)
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hc hv)
    calc
      c*v≤c*(T*max |E i| |E j|):=mul_le_mul_of_nonneg_left hm hc.le
      _=T*(c*max |E i| |E j|):=by ring
      _≤T*|E i-E j|:=mul_le_mul_of_nonneg_left hh hT.le

/-- Specialization to the normalized four-cycle strong-power spectral
model. The exact relative gap 2/3 makes the fast filter constant 3/v. -/
theorem c4_window_error (n:ℕ) (a:(Fin n→Fin 4)→ℂ) (T u v c:ℝ)
    (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c)
    (ha:∑ i,wmass a i=1) :
    let E := fun i:Fin n→Fin 4=>c*(∏ k,FractalC4Gap.c4Lam (i k))
    (∑ i,∑ j,Complex.normSq (windowDensity E a T i j-
      hybridDensity E a (fun i=>T*|E i|≤u) (fun i=>v≤T*|E i|) i j))
      ≤ (max (2*u) (3/v))^2+
        2*(∑ i,if T*|E i|≤u ∨ v≤T*|E i| then 0 else wmass a i) := by
  dsimp only
  have h:=threshold_window_error (fun i:Fin n→Fin 4=>c*(∏ k,FractalC4Gap.c4Lam (i k)))
    a T u v (2/3) hT hu hv (by norm_num) (fun i j he=>FractalC4Gap.c4_normalized_gap i j c hc he) ha
  convert h using 2 <;> ring

#print axioms phase_sub_one_le
#print axioms norm_filter_le_one
#print axioms norm_filter_fast
#print axioms filter_zero
#print axioms norm_filter_slow
#print axioms windowDensity_entry
#print axioms weighted_error
#print axioms window_hybrid_error
#print axioms threshold_window_error
#print axioms c4_window_error
end FractalWindowKernel
