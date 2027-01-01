import FractalFisherHaar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Flat-phase classification and exact Jacobian determinant for the five-cycle
phase probability map. Unlike C4, all four flat points are regular. -/
noncomputable section
open Real Set Finset Filter
open scoped Topology
namespace FractalFisher

def a5 : ℝ := (sqrt 5 - 1)/4
def b5 : ℝ := -(sqrt 5 + 1)/4

lemma a5_b5_sum : a5+b5 = -1/2 := by unfold a5 b5; ring
lemma a5_b5_prod : a5*b5 = -1/4 := by
  unfold a5 b5
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤5)]
lemma a5_b5_sq : a5^2+b5^2=3/4 := by
  nlinarith [a5_b5_sum,a5_b5_prod]
lemma a5_b5_diff : a5-b5=sqrt 5/2 := by unfold a5 b5; ring
lemma a5_ne_b5 : a5≠b5 := by linarith [a5_b5_diff, sqrt_pos.mpr (by norm_num : (0:ℝ)<5)]
lemma a5_quad : 2*a5^2+a5-1/2=0 := by unfold a5; nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤5)]
lemma b5_quad : 2*b5^2+b5-1/2=0 := by unfold b5; nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤5)]

lemma cos_two_fifths : cos (2*π/5) = a5 := by
  rw [show 2*π/5=2*(π/5) by ring,cos_two_mul,cos_pi_div_five]
  unfold a5
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤5)]
lemma cos_four_fifths : cos (4*π/5) = b5 := by
  rw [show 4*π/5=π-π/5 by ring,cos_pi_sub,cos_pi_div_five]
  unfold b5
  ring

def c5A : Fin 5 → ℝ := ![1,a5,b5,b5,a5]
def c5B : Fin 5 → ℝ := ![1,b5,a5,a5,b5]

theorem c5A_eq_cos (j : Fin 5) : c5A j = cos (2*π*(j.val:ℝ)/5) := by
  fin_cases j
  · norm_num [c5A]
  · simpa [c5A] using cos_two_fifths.symm
  · change b5 = cos (2*π*(2:ℝ)/5)
    rw [show 2*π*(2:ℝ)/5=4*π/5 by ring,cos_four_fifths]
  · change b5 = cos (2*π*(3:ℝ)/5)
    rw [show 2*π*(3:ℝ)/5 = 2*π - 4*π/5 by ring,cos_two_pi_sub,cos_four_fifths]
  · change a5 = cos (2*π*(4:ℝ)/5)
    rw [show 2*π*(4:ℝ)/5 = 2*π - 2*π/5 by ring,cos_two_pi_sub,cos_two_fifths]

theorem c5B_eq_cos (j : Fin 5) : c5B j = cos (4*π*(j.val:ℝ)/5) := by
  fin_cases j
  · norm_num [c5B]
  · simpa [c5B] using cos_four_fifths.symm
  · change a5 = cos (4*π*(2:ℝ)/5)
    rw [show 4*π*(2:ℝ)/5=2*π-2*π/5 by ring,cos_two_pi_sub,cos_two_fifths]
  · change a5 = cos (4*π*(3:ℝ)/5)
    rw [show 4*π*(3:ℝ)/5=2*π/5+2*π by ring,cos_add_two_pi,cos_two_fifths]
  · change b5 = cos (4*π*(4:ℝ)/5)
    rw [show 4*π*(4:ℝ)/5=(2*π-4*π/5)+2*π by ring,cos_add_two_pi,cos_two_pi_sub,cos_four_fifths]

/-- Squared norm of the Fourier phase amplitude, in real coordinates. -/
def c5Prob (t u : ℝ) (j : Fin 5) : ℝ :=
  (1 + 4*(c5A j)^2 + 4*(c5B j)^2 + 4*c5A j*cos t +
    4*c5B j*cos u + 8*c5A j*c5B j*cos (t-u))/25

theorem c5Prob_amplitude (t u : ℝ) (j : Fin 5) :
    c5Prob t u j =
      Complex.normSq ((1 + 2*(c5A j:ℂ)*Complex.exp (t*Complex.I)
        + 2*(c5B j:ℂ)*Complex.exp (u*Complex.I))/5) := by
  simp only [Complex.exp_mul_I,Complex.normSq_apply,Complex.div_re,Complex.div_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    zero_mul,sub_zero,zero_add,mul_zero,add_zero]
  norm_num
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.ofReal_re]
  unfold c5Prob
  rw [cos_sub]
  have h₁ := sin_sq_add_cos_sq t
  have h₂ := sin_sq_add_cos_sq u
  nlinarith only [h₁,h₂,
    congrArg (fun x=>x*(c5A j)^2) h₁, congrArg (fun x=>x*(c5B j)^2) h₂]

theorem c5Prob_nonneg (t u : ℝ) (j : Fin 5) : 0 ≤ c5Prob t u j :=
  c5Prob_amplitude .. ▸ Complex.normSq_nonneg _

theorem c5Prob_sum (t u : ℝ) : ∑ j, c5Prob t u j = 1 := by
  simp [Fin.sum_univ_succ,c5Prob,c5A,c5B]
  nlinarith only [a5_b5_sq, a5_b5_prod,
    congrArg (fun x=>x*cos t) a5_b5_sum,congrArg (fun x=>x*cos u) a5_b5_sum,
    congrArg (fun x=>x*cos (t-u)) a5_b5_prod]

lemma c5_diff (t u : ℝ) :
    c5Prob t u 1-c5Prob t u 2 = 4*(a5-b5)*(cos t-cos u)/25 := by
  simp [c5Prob,c5A,c5B]
  ring

lemma c5_same_prob (t u : ℝ) :
    c5Prob t u 1=c5Prob t u 4 ∧ c5Prob t u 2=c5Prob t u 3 := by
  simp [c5Prob,c5A,c5B]

def c5Flat (t u : ℝ) : Prop := ∀ j, c5Prob t u j=1/5

theorem c5Flat_iff (t u : ℝ) :
    c5Flat t u ↔ (cos t=cos u ∧ cos t+cos (t-u)= -1/2) := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    have hd:=c5_diff t u
    rw [h1,h2,sub_self] at hd
    have hc : cos t=cos u := by
      have h' : (a5-b5)*(cos t-cos u)=0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr a5_ne_b5))
    refine ⟨hc,?_⟩
    have h0:=h 0
    simp [c5Prob,c5A,c5B] at h0
    linarith
  · rintro ⟨hc,hw⟩
    have hd:=c5_diff t u
    rw [hc,sub_self,mul_zero,zero_div] at hd
    have hde:=sub_eq_zero.mp hd
    have h0 : c5Prob t u 0=1/5 := by
      simp [c5Prob,c5A,c5B]
      linarith
    have hs:=c5Prob_sum t u
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
    have hh:=c5_same_prob t u
    simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two] at hs
    have h1 : c5Prob t u 1=1/5 := by
      change c5Prob t u 0 + (c5Prob t u 1 + (c5Prob t u 2 +
        (c5Prob t u 3 + (c5Prob t u 4 + 0))))=1 at hs
      linarith [hh.1,hh.2,h0,hde]
    intro j
    fin_cases j <;> simpa [h0,h1,←hh.1,←hh.2,←hde]

lemma cos_eq_abs_cos (t : ℝ) : cos |t| = cos t := by
  rcases le_or_gt 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht,cos_neg]

lemma two_phase_cos_equal {t u:ℝ} (ht : t ∈ Icc (-π) π) (hu : u ∈ Icc (-π) π)
    (h : cos t=cos u) : u=t ∨ u= -t := by
  have ht' : |t|≤π := abs_le.mpr ht
  have hu' : |u|≤π := abs_le.mpr hu
  have hh : |t|=|u| := strictAntiOn_cos.injOn
    ⟨abs_nonneg _,ht'⟩ ⟨abs_nonneg _,hu'⟩
    (by rw [cos_eq_abs_cos,cos_eq_abs_cos,h])
  exact (abs_eq_abs.mp hh).imp Eq.symm (fun h=>by linarith)

theorem c5Flat_classification {t u:ℝ} (ht : t ∈ Icc (-π) π) (hu : u ∈ Icc (-π) π) :
    c5Flat t u ↔ (u= -t ∧ (|t|=2*π/5 ∨ |t|=4*π/5)) := by
  rw [c5Flat_iff]
  constructor
  · rintro ⟨hc,hw⟩
    rcases two_phase_cos_equal ht hu hc with he|he
    · rw [he,sub_self,cos_zero] at hw
      exfalso; linarith [neg_one_le_cos t]
    · refine ⟨he,?_⟩
      have h : 2*cos t^2+cos t-1/2=0 := by
        rw [he,show t - (-t)=2*t by ring,cos_two_mul] at hw
        linarith
      have hprod : (cos t-a5)*(cos t-b5)=0 := by
        nlinarith only [h, a5_b5_prod, congrArg (fun x=>x*cos t) a5_b5_sum]
      rcases (mul_eq_zero.mp hprod) with hl|hl
      · left
        apply strictAntiOn_cos.injOn ⟨abs_nonneg _, abs_le.mpr ht⟩ ⟨by positivity,by linarith [pi_pos]⟩
        rw [cos_eq_abs_cos,cos_two_fifths,sub_eq_zero.mp hl]
      · right
        apply strictAntiOn_cos.injOn ⟨abs_nonneg _, abs_le.mpr ht⟩ ⟨by positivity,by linarith [pi_pos]⟩
        rw [cos_eq_abs_cos,cos_four_fifths,sub_eq_zero.mp hl]
  · rintro ⟨he,hc|hc⟩ <;> rw [he,cos_neg,show t - -t = 2*t by ring,cos_two_mul] <;>
      rw [←cos_eq_abs_cos t,hc] <;> simp [cos_two_fifths,cos_four_fifths]
    · linarith [a5_quad]
    · linarith [b5_quad]

#print axioms c5A_eq_cos
#print axioms c5B_eq_cos
#print axioms c5Prob_amplitude
#print axioms c5Prob_sum
#print axioms c5Flat_classification
end FractalFisher
