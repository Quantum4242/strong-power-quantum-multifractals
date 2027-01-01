import FractalMixture
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Sharp finite Chernoff bounds on actual product laws, with explicit cubic
Taylor remainder. In particular the coefficient 1/2 is retained when the
directional variance is one. -/
noncomputable section
open Classical Finset Filter
open scoped Topology BigOperators
namespace FractalOverlap
open FractalEmpirical FractalTest
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def mgf (p f:V→ℝ) (t:ℝ) : ℝ := ∑ v,p v*Real.exp (t*f v)
def sampleSum (f:V→ℝ) (w:K→V) : ℝ := ∑ i,f (w i)

lemma mgf_nonneg (p f:V→ℝ) (hp:∀ v,0≤p v) (t:ℝ) :
    0≤mgf p f t := sum_nonneg fun v _=>mul_nonneg (hp v) (Real.exp_pos _).le

lemma mgf_product (p f:V→ℝ) (t:ℝ) :
    expect (K:=K) p (fun w=>Real.exp (t*sampleSum f w)) =
      (mgf p f t)^Fintype.card K := by
  have h (w:K→V):Real.exp (t*sampleSum f w)=∏ i,Real.exp (t*f (w i)) := by
    rw [sampleSum,mul_sum,Real.exp_sum]
  simp_rw [h]
  rw [FractalEmpirical.expect_product (K:=K) p (fun _ v=>Real.exp (t*f v))]
  unfold mgf
  simp

theorem chernoff (p f:V→ℝ) (hp:∀ v,0≤p v) (t:ℝ) (ht:0≤t) (a:ℝ) :
    mass (K:=K) p {w | a≤sampleSum f w} ≤
      Real.exp (-t*a)*(mgf p f t)^Fintype.card K := by
  unfold mass
  rw [←mgf_product (K:=K) p f t,←expect_const_mul]
  apply expect_mono p hp
  intro w
  simp only [Set.mem_setOf_eq,←Real.exp_add]
  split_ifs with h
  · rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h ht])
  · exact (Real.exp_pos _).le

lemma exp_cubic (x:ℝ) (hx:|x|≤1) :
    Real.exp x≤1+x+x^2/2+|x|^3 := by
  have hb:=Real.exp_bound (n:=3) hx (by omega)
  have hh := (abs_le.mp hb).2
  norm_num [Finset.sum_range_succ,Nat.factorial_succ] at hh
  have h3:0≤|x|^3:=by positivity
  linarith

lemma mgf_taylor (p f:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (hm:∑ v,p v*f v=0) {σ2:ℝ} (hv:∑ v,p v*(f v)^2≤σ2)
    (B:ℝ) (hb:0≤B) (hf:∀ v,|f v|≤B) (t:ℝ) (ht:|t| *B≤1) :
    mgf p f t≤Real.exp (t^2*σ2/2+|t|^3*B^3) := by
  have h (v:V):
      Real.exp (t*f v)≤1+t*f v+t^2*(f v)^2/2+|t|^3*B^3 := by
    have ht' : |t*f v|≤1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hf v) (abs_nonneg _)).trans ht
    have he:=exp_cubic (t*f v) ht'
    rw [abs_mul,mul_pow,mul_pow] at he
    have hc: |t|^3*|f v|^3≤|t|^3*B^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf v) 3) (by positivity)
    linarith
  unfold mgf
  calc
    _≤∑ v,p v*(1+t*f v+t^2*(f v)^2/2+|t|^3*B^3) :=
      sum_le_sum fun v _=>mul_le_mul_of_nonneg_left (h v) (hp v)
    _=1+t^2*(∑ v,p v*(f v)^2)/2+|t|^3*B^3 := by
      have he (v:V):p v*(1+t*f v+t^2*(f v)^2/2+|t|^3*B^3)
         =p v+t*(p v*f v)+(t^2/2)*(p v*(f v)^2)+(|t|^3*B^3)*p v := by ring
      simp_rw [he,sum_add_distrib,←mul_sum,hs,hm,mul_zero,add_zero,mul_one]
      ring
    _≤1+(t^2*σ2/2+|t|^3*B^3) := by
      have hle:=mul_le_mul_of_nonneg_left hv (sq_nonneg t)
      linarith
    _≤_ :=by linarith [Real.add_one_le_exp (t^2*σ2/2+|t|^3*B^3)]

/-- Directional tail bound with exact quadratic coefficient and explicit cubic error. -/
theorem directional_moderate (p f:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (hm:∑ v,p v*f v=0) (hv:∑ v,p v*(f v)^2≤1)
    (B:ℝ) (hb:0≤B) (hf:∀ v,|f v|≤B) (r:ℝ) (hr:0≤r) (ht:r*B≤1) :
    mass (K:=K) p {w | (Fintype.card K:ℝ)*r≤sampleSum f w} ≤
      Real.exp ((Fintype.card K:ℝ)*(-r^2/2+r^3*B^3)) := by
  refine (chernoff p f hp r hr _).trans ?_
  have hh:=mgf_taylor p f hp hs hm hv B hb hf r (by simpa [abs_of_nonneg hr] using ht)
  have hpw:=pow_le_pow_left₀ (mgf_nonneg p f hp r) hh (Fintype.card K)
  rw [abs_of_nonneg hr] at hpw
  refine (mul_le_mul_of_nonneg_left hpw (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  ring

/-- Centered Bernoulli indicators have uniformly bounded variance and absolute value. -/
lemma centered_abs (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1) (v a:V) :
    |centered p v a|≤1 := by
  unfold centered indicator
  have h1:=p_le_one p hp hs v
  split_ifs <;> exact abs_le.mpr ⟨by linarith [hp v],by linarith [hp v]⟩

theorem empirical_positive_tail (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (v:V) (hk:Fintype.card K≠0) (r:ℝ) (hr:0≤r) (hr':r≤1/4) :
    mass (K:=K) p {w | r≤empirical v w-p v} ≤
      Real.exp (-(Fintype.card K:ℝ)*r^2/4) := by
  have hn:(0:ℝ)<(Fintype.card K:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have h1 : ∑ a,p a*(centered p v a)^2≤1 := by
    rw [centered_second p hs]
    nlinarith [p_le_one p hp hs v,hp v,sq_nonneg (p v)]
  have h:=directional_moderate (K:=K) p (centered p v) hp hs
    (centered_mean p hs v) h1 1 zero_le_one (centered_abs p hp hs v) r hr (by linarith)
  have hset : {w:K→V | r≤empirical v w-p v} =
      {w | (Fintype.card K:ℝ)*r≤sampleSum (centered p v) w} := by
    ext w
    simp only [Set.mem_setOf_eq,empirical_deviation p v w hk,sampleSum,centeredSum]
    rw [le_div_iff₀ hn,mul_comm r]
  rw [hset]
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hm:r^3≤r^2/4:=by nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg r)]
  nlinarith [mul_le_mul_of_nonneg_left hm hn.le]

theorem empirical_negative_tail (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (v:V) (hk:Fintype.card K≠0) (r:ℝ) (hr:0≤r) (hr':r≤1/4) :
    mass (K:=K) p {w | r≤p v-empirical v w} ≤
      Real.exp (-(Fintype.card K:ℝ)*r^2/4) := by
  have hn:(0:ℝ)<(Fintype.card K:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have h1 : ∑ a,p a*(-centered p v a)^2≤1 := by
    simp only [neg_sq,centered_second p hs]
    nlinarith [p_le_one p hp hs v,hp v,sq_nonneg (p v)]
  have h0 : ∑ a,p a*(-centered p v a)=0 := by
    simp_rw [mul_neg,Finset.sum_neg_distrib,centered_mean p hs,neg_zero]
  have h:=directional_moderate (K:=K) p (fun a=>-centered p v a) hp hs h0 h1
    1 zero_le_one (fun a=>by simpa using centered_abs p hp hs v a) r hr (by linarith)
  have hset : {w:K→V | r≤p v-empirical v w} =
      {w | (Fintype.card K:ℝ)*r≤sampleSum (fun a=>-centered p v a) w} := by
    ext w
    simp only [Set.mem_setOf_eq,sampleSum,sum_neg_distrib]
    have hh:=empirical_deviation p v w hk
    rw [show p v-empirical v w=-(empirical v w-p v) by ring,hh,←neg_div,le_div_iff₀ hn,mul_comm r,centeredSum]
  rw [hset]
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hm:r^3≤r^2/4:=by nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg r)]
  nlinarith [mul_le_mul_of_nonneg_left hm hn.le]

theorem empirical_abs_tail (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (v:V) (hk:Fintype.card K≠0) (r:ℝ) (hr:0≤r) (hr':r≤1/4) :
    mass (K:=K) p {w|r≤|empirical v w-p v|}≤
      2*Real.exp (-(Fintype.card K:ℝ)*r^2/4) := by
  let A:Bool→Set (K→V):=fun b=> if b then {w|r≤empirical v w-p v} else {w|r≤p v-empirical v w}
  have h:=mass_union_bound (K:=K) p hp A {w|r≤|empirical v w-p v|}
    (by
      intro w hw
      change r≤|empirical v w-p v| at hw
      rcases (le_abs.mp hw) with hh|hh
      · exact ⟨true,by simpa [A] using hh⟩
      · exact ⟨false,by simp [A]; linarith⟩)
  have h' (b:Bool):mass p (A b)≤Real.exp (-(Fintype.card K:ℝ)*r^2/4) := by
    cases b
    · simpa [A] using empirical_negative_tail (K:=K) p hp hs v hk r hr hr'
    · simpa [A] using empirical_positive_tail (K:=K) p hp hs v hk r hr hr'
  refine h.trans ((sum_le_sum fun b _=>h' b).trans_eq ?_)
  simp [two_mul]

#print axioms chernoff
#print axioms exp_cubic
#print axioms mgf_taylor
#print axioms directional_moderate
#print axioms empirical_abs_tail
end FractalOverlap
