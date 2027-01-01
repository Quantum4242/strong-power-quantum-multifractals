import FractalPhysical
import Mathlib.Tactic.Linarith

/-! A sharp elementary relative gap for the C4 product spectrum.
No logarithmic-forms estimates are needed in this model. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalC4Gap

def signedPow (s:Bool) (a:ℕ) : ℝ := if s then 3^a else -(3^a)

theorem abs_signedPow (s:Bool) (a:ℕ) : |signedPow s a|=(3:ℝ)^a := by
  cases s <;> simp [signedPow,abs_of_nonneg (by positivity : (0:ℝ)≤3^a)]

theorem positive_pow_gap {a b:ℕ} (h:b<a) :
    (3:ℝ)^a-(3:ℝ)^b ≥ (2/3:ℝ)*(3:ℝ)^a := by
  have hle : (3:ℝ)^(b+1) ≤ (3:ℝ)^a := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at hle
  linarith

theorem signed_gap (s t:Bool) (a b:ℕ) (h:signedPow s a≠signedPow t b) :
    |signedPow s a-signedPow t b| ≥ (2/3:ℝ)*max |signedPow s a| |signedPow t b| := by
  rw [abs_signedPow,abs_signedPow]
  by_cases he:s=t
  · subst t
    have hab:a≠b := fun e=>h (congrArg (signedPow s) e)
    rcases lt_or_gt_of_ne hab with hab|hba
    · have hp : (3:ℝ)^a ≤ 3^b := pow_le_pow_right₀ (by norm_num) hab.le
      rw [max_eq_right hp]
      have hg := positive_pow_gap hab
      cases s
      · simp only [signedPow,Bool.false_eq_true,if_false,neg_sub_neg]
        rw [abs_of_nonneg (sub_nonneg.mpr hp)]
        exact hg
      · simp only [signedPow,if_true]
        rw [abs_of_nonpos (sub_nonpos.mpr hp)]
        linarith
    · have hp : (3:ℝ)^b ≤ 3^a := pow_le_pow_right₀ (by norm_num) hba.le
      rw [max_eq_left hp]
      have hg := positive_pow_gap hba
      cases s
      · simp only [signedPow,Bool.false_eq_true,if_false,neg_sub_neg]
        rw [abs_of_nonpos (sub_nonpos.mpr hp)]
        linarith
      · simp only [signedPow,if_true]
        rw [abs_of_nonneg (sub_nonneg.mpr hp)]
        exact hg
  · have hpa : (0:ℝ) ≤ 3^a := by positivity
    have hpb : (0:ℝ) ≤ 3^b := by positivity
    have hmax : max ((3:ℝ)^a) (3^b) ≤ 3^a+3^b :=
      max_le (by linarith) (by linarith)
    cases s <;> cases t
    · contradiction
    · simp only [signedPow,Bool.false_eq_true,if_false,if_true]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · simp only [signedPow,Bool.false_eq_true,if_false,if_true]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · contradiction

theorem scaled_gap (c:ℝ) (hc:0<c) (s t:Bool) (a b:ℕ)
    (hne:c*signedPow s a≠c*signedPow t b) :
    |c*signedPow s a-c*signedPow t b| ≥ (2/3:ℝ)*
      max |c*signedPow s a| |c*signedPow t b| := by
  have h:signedPow s a≠signedPow t b := fun he=>hne (congrArg (c*·) he)
  have hg:=signed_gap s t a b h
  rw [←mul_sub,abs_mul,abs_of_pos hc,abs_mul,abs_mul,abs_of_pos hc,
      ←mul_max_of_nonneg _ _ hc.le]
  nlinarith [mul_le_mul_of_nonneg_left hg hc.le]

theorem signedPow_mul (s t:Bool) (a b:ℕ) :
    signedPow s a*signedPow t b=signedPow (s==t) (a+b) := by
  cases s <;> cases t <;> simp [signedPow,pow_add]

def c4Lam (i:Fin 4) : ℝ := (![3,1,1,-1]:Fin 4→ℝ) i

theorem c4Lam_signed (i:Fin 4) : ∃ s a,c4Lam i=signedPow s a := by
  fin_cases i
  · exact ⟨true,1,by norm_num [c4Lam,signedPow]⟩
  · exact ⟨true,0,by norm_num [c4Lam,signedPow]⟩
  · exact ⟨true,0,by norm_num [c4Lam,signedPow]⟩
  · exact ⟨false,0,by norm_num [c4Lam,signedPow]⟩

theorem c4_product_signed {K:Type*} [Fintype K] (a:K→Fin 4) :
    ∃ s m, (∏ i,c4Lam (a i))=signedPow s m := by
  classical
  have h (T:Finset K) : ∃ s m,(∏ i∈T,c4Lam (a i))=signedPow s m := by
    induction T using Finset.induction_on with
    | empty => exact ⟨true,0,by simp [signedPow]⟩
    | insert i T hi ih =>
      obtain ⟨s,m,hm⟩:=ih
      obtain ⟨t,n,hn⟩:=c4Lam_signed (a i)
      exact ⟨t==s,n+m,by rw [Finset.prod_insert hi,hn,hm,signedPow_mul]⟩
  exact h univ

theorem c4_normalized_gap {K:Type*} [Fintype K] (a b:K→Fin 4)
    (c:ℝ) (hc:0<c) (hne:c*(∏ i,c4Lam (a i))≠c*(∏ i,c4Lam (b i))) :
    |c*(∏ i,c4Lam (a i))-c*(∏ i,c4Lam (b i))| ≥ (2/3:ℝ)*
      max |c*(∏ i,c4Lam (a i))| |c*(∏ i,c4Lam (b i))| := by
  obtain ⟨s,m,hm⟩:=c4_product_signed a
  obtain ⟨t,n,hn⟩:=c4_product_signed b
  rw [hm,hn] at hne ⊢
  exact scaled_gap c hc s t m n hne

#print axioms positive_pow_gap
#print axioms signed_gap
#print axioms scaled_gap
#print axioms c4_product_signed
#print axioms c4_normalized_gap
end FractalC4Gap
