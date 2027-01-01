import FractalFisherC5
import Mathlib.NumberTheory.Real.Irrational

/-! The three shifted C5 eigenvalues have no collision of distinct
multiplicity triples of the same total degree. The sign adds no further
ambiguity once the multiplicities agree. -/
noncomputable section
open Real
namespace FractalFisher

def c5Phi : ℝ := (1 + sqrt 5)/2
def c5Psi : ℝ := (1 - sqrt 5)/2

def QuadPair (x y : ℝ) : Prop :=
  ∃ a b : ℚ, x=(a:ℝ)+(b:ℝ)*sqrt 5 ∧ y=(a:ℝ)-(b:ℝ)*sqrt 5

lemma qp_mul {x y u v:ℝ} (h:QuadPair x y) (g:QuadPair u v) :
    QuadPair (x*u) (y*v) := by
  obtain ⟨a,b,rfl,rfl⟩:=h
  obtain ⟨c,d,rfl,rfl⟩:=g
  refine ⟨a*c+5*b*d,a*d+b*c,?_,?_⟩ <;> push_cast <;>
    linear_combination ((b:ℝ)*(d:ℝ)) * (Real.sq_sqrt (by norm_num: (0:ℝ)≤5))

lemma qp_pow {x y:ℝ} (h:QuadPair x y) (n:ℕ) : QuadPair (x^n) (y^n) := by
  induction n with
  | zero => exact ⟨1,0,by norm_num,by norm_num⟩
  | succ n ih => simpa only [pow_succ] using qp_mul ih h

lemma qp_inj {x y z:ℝ} (h:QuadPair x y) (g:QuadPair x z) : y=z := by
  obtain ⟨a,b,ha,hb⟩:=h
  obtain ⟨c,d,hc,hd⟩:=g
  have hs : (a:ℝ)+(b:ℝ)*sqrt 5=(c:ℝ)+(d:ℝ)*sqrt 5:=ha.symm.trans hc
  have hbd : b=d := by
    by_contra hne
    have hirr : Irrational (sqrt 5):=by simpa using Nat.prime_five.irrational_sqrt
    apply hirr
    refine ⟨(c-a)/(b-d),?_⟩
    push_cast
    apply (div_eq_iff ?_).2
    · linarith
    · exact_mod_cast (sub_ne_zero.mpr hne)
  subst d
  have hac:(a:ℝ)=(c:ℝ):=by linarith
  linarith
lemma phi_pair : QuadPair c5Phi c5Psi :=
  ⟨1/2,1/2,by unfold c5Phi; norm_num; ring,by unfold c5Psi; norm_num; ring⟩
lemma psi_pair : QuadPair c5Psi c5Phi :=
  ⟨1/2,-1/2,by unfold c5Psi; norm_num; ring,by unfold c5Phi; norm_num; ring⟩
lemma three_pair : QuadPair 3 3 := ⟨3,0,by norm_num,by norm_num⟩
lemma phi_gt : 1<c5Phi := by
  unfold c5Phi
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num:(0:ℝ)≤5)]
lemma phi_psi : c5Phi*c5Psi= -1 := by
  unfold c5Phi c5Psi
  nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤5)]
lemma psi_neg : c5Psi<0 := by
  nlinarith [phi_gt,phi_psi]
lemma phi_abs_psi : c5Phi*|c5Psi|=1 := by
  rw [abs_of_neg psi_neg,mul_neg,phi_psi,neg_neg]

theorem c5_product_rigidity (a b c d e f:ℕ) (ht:a+b+c=d+e+f)
    (h:(3:ℝ)^a*c5Phi^b*c5Psi^c=3^d*c5Phi^e*c5Psi^f) :
    a=d ∧ b=e ∧ c=f := by
  have h1 := qp_mul (qp_mul (qp_pow three_pair a) (qp_pow phi_pair b)) (qp_pow psi_pair c)
  have h2 := qp_mul (qp_mul (qp_pow three_pair d) (qp_pow phi_pair e)) (qp_pow psi_pair f)
  rw [h] at h1
  have hc := qp_inj h1 h2
  have ha := congrArg abs (congrArg₂ (· * ·) h hc)
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num:(0:ℝ)<3),abs_of_pos (lt_trans zero_lt_one phi_gt)] at ha
  have ha' : (3:ℝ)^(a+a)=(3:ℝ)^(d+d) := by
    calc
      _ = 3^a*c5Phi^b*|c5Psi|^c*(3^a*|c5Psi|^b*c5Phi^c) := by
        rw [pow_add]
        calc
          3^a*3^a = 3^a*3^a*(c5Phi*|c5Psi|)^b*(c5Phi*|c5Psi|)^c := by simp [phi_abs_psi]
          _ = _ := by simp only [mul_pow]; ring
      _ = _ := by
        rw [ha,pow_add]
        calc
          _ = 3^d*3^d*(c5Phi*|c5Psi|)^e*(c5Phi*|c5Psi|)^f := by simp only [mul_pow]; ring
          _ = _ := by simp [phi_abs_psi]
  have had : a=d := by
    have ht' := (pow_right_injective₀ (by norm_num:(0:ℝ)<3) (by norm_num:(3:ℝ)≠1)) ha'
    omega
  subst d
  have habs := congrArg abs h
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num:(0:ℝ)<3),abs_of_pos (lt_trans zero_lt_one phi_gt)] at habs
  have hh : c5Phi^b*|c5Psi|^c = c5Phi^e*|c5Psi|^f := by
    apply mul_left_cancel₀ (pow_ne_zero a (by norm_num:(3:ℝ)≠0))
    simpa only [mul_assoc] using habs
  have hp (k:ℕ): c5Phi^k*|c5Psi|^k=1 := by rw [←mul_pow,phi_abs_psi,one_pow]
  have hbc : c5Phi^(b+f)=c5Phi^(e+c) := by
    have hm := congrArg (fun x:ℝ=>x*(c5Phi^c*c5Phi^f)) hh
    calc
      _ = (c5Phi^b*|c5Psi|^c)*(c5Phi^c*c5Phi^f) := by
        rw [pow_add,show c5Phi^b*|c5Psi|^c*(c5Phi^c*c5Phi^f)=
          c5Phi^b*c5Phi^f*(c5Phi^c*|c5Psi|^c) by ring,hp,mul_one]
      _ = _ := by
        rw [hm,pow_add,show c5Phi^e*|c5Psi|^f*(c5Phi^c*c5Phi^f)=
          c5Phi^e*c5Phi^c*(c5Phi^f*|c5Psi|^f) by ring,hp,mul_one]
  have hs := (pow_right_injective₀ (lt_trans zero_lt_one phi_gt) phi_gt.ne') hbc
  omega

#print axioms c5_product_rigidity
end FractalFisher
