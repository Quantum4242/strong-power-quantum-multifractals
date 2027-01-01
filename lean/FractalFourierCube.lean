import FractalSignedLattice
import FractalLaplace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Finset Real FractalLaplace FractalCesaro
open FractalSignedLattice FractalLatticeMoment
open scoped ComplexConjugate
namespace FractalFourierCube
variable {r : ℕ} {S : Type*} [Fintype S]

theorem axis (k : ℤ) :
    (∫ t in Set.Icc (-π) π, phase k t) = if k = 0 then (2*π:ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [phase,Measure.real,Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by positivity)]
    push_cast; ring
  have h : phase k π = phase k (-π) := by
    unfold phase
    rw [show Complex.I * ((k:ℝ):ℂ) * (π:ℂ) =
      Complex.I * ((k:ℝ):ℂ) * ((-π:ℝ):ℂ) + (k:ℂ)*(2*π*Complex.I) by push_cast; ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hc (a b : ℝ) := (continuous_phase k).intervalIntegrable a b (μ:=volume)
  rw [ite_eq_right hk,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    ← intervalIntegral.integral_add_adjacent_intervals (hc (-π) 0) (hc 0 π),
    intervalIntegral.integral_symm,integral_phase _ _ (Int.cast_ne_zero.mpr hk),
    integral_phase _ _ (Int.cast_ne_zero.mpr hk),h,neg_add_cancel]

def freq (v : Label r) (x : Space r) := ∑ j, ((v.2 j):ℝ)*x j
def char (s : ZMod 2) (v : Label r) (x : Space r) : ℂ :=
  (signTwo (s*v.1) : ℂ) * phase (freq v x) 1

lemma char_add (s : ZMod 2) (v w : Label r) (x : Space r) :
    char s (v+w) x = char s v x * char s w x := by
  have h : freq (v+w) x = freq v x + freq w x := by
    simp [freq,add_mul,sum_add_distrib]
  simp only [char,Prod.fst_add,mul_add,signTwo_add,h,phase,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_one,mul_one,Complex.exp_add]
  ring

lemma char_zero (s : ZMod 2) (x : Space r) : char s 0 x = 1 := by
  simp [char,signTwo,freq,phase]

lemma char_norm (s : ZMod 2) (v : Label r) (x : Space r) :
    Complex.normSq (char s v x) = 1 := by
  simp [Complex.normSq_eq_norm_sq,char,signTwo_abs,phase_norm]

lemma char_sub (s : ZMod 2) (v w : Label r) (x : Space r) :
    char s v x * conj (char s w x) = char s (v-w) x := by
  conv_lhs => lhs; rw [←sub_add_cancel v w,char_add]
  rw [mul_assoc,Complex.mul_conj,char_norm,Complex.ofReal_one,mul_one]

lemma char_cont (s : ZMod 2) (v : Label r) : Continuous (char s v) := by
  unfold char phase freq
  fun_prop

theorem character_integral (s : ZMod 2) (v : Label r) :
    (∫ x in cube r, char s v x) =
      if v.2 = 0 then (signTwo (s*v.1):ℂ)*(2*π:ℂ)^r else 0 := by
  have hh : cube r = Set.univ.pi (fun _ : Fin r => Set.Icc (-π) π) := by
    ext x
    simp [cube,Metric.mem_closedBall,pi_norm_le_iff_of_nonneg pi_pos.le,abs_le,Pi.le_def,forall_and]
  have e (x : Space r) : phase (freq v x) 1 = ∏ j, phase (v.2 j) (x j) := by
    simp [phase,freq,Finset.mul_sum,←Complex.exp_sum,mul_assoc]
  rw [hh]
  unfold char
  simp_rw [e]
  rw [integral_const_mul]
  change _ * (∫ x : Space r, ∏ j, phase (v.2 j) (x j)
    ∂(Measure.pi (fun _ : Fin r => (volume : Measure ℝ))).restrict _) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod
    (fun j : Fin r => phase (v.2 j))]
  simp_rw [axis]
  by_cases h : v.2 = 0
  · simp [h]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h,Finset.prod_eq_zero (mem_univ j) (ite_eq_right hj),mul_zero]

theorem both (v : Label r) :
    (∫ x in cube r, char 0 v x) + (∫ x in cube r, char 1 v x) =
      if v = 0 then 2*(2*π:ℂ)^r else 0 := by
  rw [character_integral,character_integral]
  by_cases h : v.2 = 0
  · by_cases g : v.1 = 0
    · have hv : v = 0 := Prod.ext g h
      simp [hv,signTwo,two_mul]
    · have hv : v ≠ 0 := fun e => g (by rw [e];rfl)
      simp [hv,g,h,signTwo]
  · have hv : v ≠ 0 := fun e => h (by rw [e];rfl)
    simp [h,hv]

def wave (p : S → ℝ) (a : S → Label r) (s : ZMod 2) (x : Space r) :=
  ∑ i, (p i : ℂ) * char s (a i) x
def kernel (p : S → ℝ) (a : S → Label r) (s : ZMod 2) (x : Space r) :=
  Complex.normSq (wave p a s x)
def moment (p : S → ℝ) (a : S → Label r) (s : ZMod 2) (n : ℕ) :=
  ∫ x in cube r, kernel p a s x ^ n

theorem wave_pow (p : S → ℝ) (a : S → Label r) (s : ZMod 2) (x : Space r) (n : ℕ) :
    wave p a s x ^ n =
      ∑ u : Fin n → S, (wordWeight p u : ℂ) * char s (labelSum a u) x := by
  rw [←show (∏ _ : Fin n, wave p a s x) = wave p a s x ^ n by simp]
  unfold wave
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib,wordWeight,←Complex.ofReal_prod,labelSum]
  congr 1
  generalize (univ : Finset (Fin n)) = t
  induction t using Finset.induction_on with
  | empty => simp [char_zero]
  | insert i t h ih => rw [prod_insert h,sum_insert h,char_add,ih]

theorem moment_expand (p : S → ℝ) (a : S → Label r) (s : ZMod 2) (n : ℕ) :
    (moment p a s n : ℂ) = ∑ u : Fin n → S, ∑ v : Fin n → S,
      ((wordWeight p u:ℂ) * (wordWeight p v:ℂ)) *
      ∫ x in cube r, char s (labelSum a u - labelSum a v) x := by
  have e (x : Space r) : ((kernel p a s x ^ n : ℝ):ℂ) =
      ∑ u : Fin n → S, ∑ v : Fin n → S,
        ((wordWeight p u:ℂ) * (wordWeight p v:ℂ)) *
          char s (labelSum a u - labelSum a v) x := by
    unfold kernel
    rw [← map_pow,←Complex.mul_conj,wave_pow]
    simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [mul_mul_mul_comm,char_sub]
  have hi (u v : Fin n → S) : Integrable (fun x =>
      ((wordWeight p u:ℂ) * (wordWeight p v:ℂ)) *
        char s (labelSum a u - labelSum a v) x) (volume.restrict (cube r)) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (continuous_const.mul (char_cont _ _)).continuousOn
  unfold moment
  rw [←integral_complex_ofReal]
  simp_rw [e]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hi u v))]
  apply sum_congr rfl
  intro u _
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  simp_rw [integral_const_mul]

theorem inversion (p : S → ℝ) (a : S → Label r) (n : ℕ) :
    moment p a 0 n + moment p a 1 n = 2 * (2*π)^r * signedCollision p a n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,moment_expand,moment_expand,←Finset.sum_add_distrib]
  unfold signedCollision
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [←mul_add,both]
  by_cases h : labelSum a u = labelSum a v
  · simp [h]; ring
  · simp [h,sub_eq_zero]

#print axioms axis
#print axioms character_integral
#print axioms moment_expand
#print axioms inversion
end FractalFourierCube
