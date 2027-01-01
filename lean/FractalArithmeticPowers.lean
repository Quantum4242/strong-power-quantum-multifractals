import FractalC4Gap
noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalArithmetic
def signedPow (q:ℝ) (s:Bool) (a:ℕ) : ℝ := if s then q^a else -(q^a)

theorem abs_signedPow (q:ℝ) (hq:1<q) (s:Bool) (a:ℕ) : |signedPow q s a|=q^a := by
  cases s <;> simp [signedPow,abs_of_nonneg (by positivity : (0:ℝ)≤q^a)]

theorem positive_pow_gap (q:ℝ) (hq:1<q) {a b:ℕ} (h:b<a) :
    q^a-q^b ≥ (1-q⁻¹)*q^a := by
  have hle : q^(b+1) ≤ q^a := pow_le_pow_right₀ hq.le h
  rw [pow_succ] at hle
  have hqp:0<q:= by linarith
  have hh := (le_div_iff₀ hqp).2 (by simpa [mul_comm] using hle)
  rw [div_eq_mul_inv] at hh
  nlinarith

theorem signed_gap (q:ℝ) (hq:1<q) (s t:Bool) (a b:ℕ) (h:signedPow q s a≠signedPow q t b) :
    |signedPow q s a-signedPow q t b| ≥ (1-q⁻¹)*max |signedPow q s a| |signedPow q t b| := by
  rw [abs_signedPow q hq,abs_signedPow q hq]
  by_cases he:s=t
  · subst t
    have hab:a≠b := fun e=>h (congrArg (signedPow q s) e)
    rcases lt_or_gt_of_ne hab with hab|hba
    · have hp : q^a ≤ q^b := pow_le_pow_right₀ hq.le hab.le
      rw [max_eq_right hp]
      have hg := positive_pow_gap q hq hab
      cases s
      · simp only [signedPow,Bool.false_eq_true,ite_false,neg_sub_neg]
        rw [abs_of_nonneg (sub_nonneg.mpr hp)]
        exact hg
      · simp only [signedPow,ite_true]
        rw [abs_of_nonpos (sub_nonpos.mpr hp)]
        linarith
    · have hp : q^b ≤ q^a := pow_le_pow_right₀ hq.le hba.le
      rw [max_eq_left hp]
      have hg := positive_pow_gap q hq hba
      cases s
      · simp only [signedPow,Bool.false_eq_true,ite_false,neg_sub_neg]
        rw [abs_of_nonpos (sub_nonpos.mpr hp)]
        linarith
      · simp only [signedPow,ite_true]
        rw [abs_of_nonneg (sub_nonneg.mpr hp)]
        exact hg
  · have hpa : (0:ℝ) ≤ q^a := by positivity
    have hpb : (0:ℝ) ≤ q^b := by positivity
    have hmax : max (q^a) (q^b) ≤ q^a+q^b :=
      max_le (by linarith) (by linarith)
    have hi:0≤q⁻¹:=inv_nonneg.mpr (by linarith)
    have hm:0≤max (q^a) (q^b):=le_trans hpa (le_max_left _ _)
    have hmul := mul_nonneg hi hm
    cases s <;> cases t
    · contradiction
    · simp only [signedPow,Bool.false_eq_true,ite_false,ite_true]
      rw [abs_of_nonpos (by linarith)]
      nlinarith
    · simp only [signedPow,Bool.false_eq_true,ite_false,ite_true]
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    · contradiction

theorem scaled_gap (q:ℝ) (hq:1<q) (c:ℝ) (hc:0<c) (s t:Bool) (a b:ℕ)
    (hne:c*signedPow q s a≠c*signedPow q t b) :
    |c*signedPow q s a-c*signedPow q t b| ≥ (1-q⁻¹)*
      max |c*signedPow q s a| |c*signedPow q t b| := by
  have h:signedPow q s a≠signedPow q t b := fun he=>hne (congrArg (c*·) he)
  have hg:=signed_gap q hq s t a b h
  rw [←mul_sub,abs_mul,abs_of_pos hc,abs_mul,abs_mul,abs_of_pos hc,
      ←mul_max_of_nonneg _ _ hc.le]
  nlinarith [mul_le_mul_of_nonneg_left hg hc.le]

theorem signedPow_mul (q:ℝ) (s t:Bool) (a b:ℕ) :
    signedPow q s a*signedPow q t b=signedPow q (s==t) (a+b) := by
  cases s <;> cases t <;> simp [signedPow,pow_add]


/-- Products of an arbitrary finite alphabet of signed nonnegative powers of one
real base have a uniform relative gap, independent of depth. -/
theorem word_signed {K V:Type*} [Fintype K] (q:ℝ) (e:V→ℝ)
    (he:∀ i,∃ s a,e i=signedPow q s a) (w:K→V) :
    ∃ s m,(∏ i,e (w i))=signedPow q s m := by
  classical
  have h (T:Finset K) : ∃ s m,(∏ i∈T,e (w i))=signedPow q s m := by
    induction T using Finset.induction_on with
    | empty => exact ⟨true,0,by simp [signedPow]⟩
    | insert i T hi ih =>
      obtain ⟨s,m,hm⟩:=ih
      obtain ⟨t,n,hn⟩:=he (w i)
      exact ⟨t==s,n+m,by rw [Finset.prod_insert hi,hn,hm,signedPow_mul]⟩
  exact h univ

theorem geometric_product_gap {K V:Type*} [Fintype K] (q:ℝ) (hq:1<q) (e:V→ℝ)
    (he:∀ i,∃ s a,e i=signedPow q s a) (c:ℝ) (hc:0<c) (w z:K→V)
    (hne:c*(∏ i,e (w i))≠c*(∏ i,e (z i))) :
    (1-q⁻¹)*max |c*(∏ i,e (w i))| |c*(∏ i,e (z i))|≤
      |c*(∏ i,e (w i))-c*(∏ i,e (z i))| := by
  obtain ⟨s,m,hm⟩:=word_signed q e he w
  obtain ⟨t,n,hn⟩:=word_signed q e he z
  rw [hm,hn] at hne ⊢
  exact scaled_gap q hq c hc s t m n hne

theorem geometric_gap_positive (q:ℝ) (hq:1<q):0<1-q⁻¹ := by
  have hq' : 0<q := by linarith
  have h := (inv_lt_one₀ hq').2 hq
  linarith

#print axioms geometric_product_gap
#print axioms geometric_gap_positive
end FractalArithmetic
