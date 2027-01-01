import FractalSwitchPhysicalPointwise
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! A finite coefficient-norm estimate replacing the arc integral in
Supplement E §3 by evaluation at one unit complex phase. -/
noncomputable section
open Classical Finset Polynomial Filter
open scoped Topology
namespace FractalSwitch
variable {K : Type*} [Fintype K]

def linPoly (r a : K→ℝ) : Polynomial ℝ :=
  ∏ i, (C (r i) + C (a i)*X)

lemma coeff_zero_bound (r a : K→ℝ) :
    (linPoly r a).coeff 0 = ∏ i,r i := by
  unfold linPoly
  rw [←Polynomial.constantCoeff_apply,map_prod]
  apply prod_congr rfl
  intro i _
  rw [Polynomial.constantCoeff_apply,coeff_add,Polynomial.mul_coeff_zero]
  simp

lemma coeff_one_bound (r a : K→ℝ) (h : ∀ i, |a i|≤|r i|) :
    |(linPoly r a).coeff 1| ≤ (Fintype.card K:ℝ)*|(linPoly r a).coeff 0| := by
  have hh (s:Finset K) : |(∏ i∈s,(C (r i)+C (a i)*X)).coeff 1|≤
      (s.card:ℝ)*|(∏ i∈s,(C (r i)+C (a i)*X)).coeff 0| := by
    induction s using Finset.induction_on with
    | empty => norm_num [Polynomial.coeff_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,card_insert_of_notMem hi,Nat.cast_succ]
      let p := ∏ j∈s,(C (r j)+C (a j)*X)
      change |((C (r i)+C (a i)*X)*p).coeff 1|≤ ((s.card:ℝ)+1)*|((C (r i)+C (a i)*X)*p).coeff 0|
      have he : ((C (r i)+C (a i)*X)*p).coeff 1=r i*p.coeff 1+a i*p.coeff 0 := by
        rw [add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_mul]
      have h0 : ((C (r i):Polynomial ℝ)+C (a i)*X).coeff 0=r i := by
        rw [coeff_add,Polynomial.mul_coeff_zero]
        simp
      rw [he,Polynomial.mul_coeff_zero,h0,abs_mul]
      calc
        _≤|r i*p.coeff 1| +|a i*p.coeff 0| := abs_add_le _ _
        _=|r i| *|p.coeff 1| +|a i| *|p.coeff 0| := by rw [abs_mul,abs_mul]
        _≤|r i| *((s.card:ℝ)*|p.coeff 0|)+|r i| *|p.coeff 0| :=
          add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _))
        _=_ := by ring
  simpa [linPoly] using hh univ

lemma linPoly_degree (r a : K→ℝ) : (linPoly r a).natDegree≤Fintype.card K := by
  unfold linPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _≤∑ _:K,1 := sum_le_sum fun i _ => by
      exact (natDegree_add_le _ _).trans (max_le
        ((natDegree_C _).trans_le (by omega))
        ((natDegree_mul_le).trans (by simp)))
    _=_ := by simp

lemma cauchy_eval (p : Polynomial ℝ) (n:ℕ) (hn:p.natDegree≤n) (z:ℂ)
    (hz:Complex.normSq z=1) :
    Complex.normSq (p.eval₂ (algebraMap ℝ ℂ) z) ≤
      ((n:ℝ)+1)*∑ j∈range (n+1), (p.coeff j)^2 := by
  rw [eval₂_eq_sum_range' _ (by omega : p.natDegree<n+1)]
  simp only [Complex.normSq_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im]
  let S:=range (n+1)
  have h1:=sum_mul_sq_le_sq_mul_sq S p.coeff (fun j=>(z^j).re)
  have h2:=sum_mul_sq_le_sq_mul_sq S p.coeff (fun j=>(z^j).im)
  have hh : ∑ j∈S,((z^j).re)^2+∑ j∈S,((z^j).im)^2=(n:ℝ)+1 := by
    rw [←sum_add_distrib]
    have h (j:ℕ) : ((z^j).re)^2+((z^j).im)^2=1 := by
      rw [←show Complex.normSq (z^j) = ((z^j).re)^2+((z^j).im)^2 by simp [Complex.normSq_apply,pow_two]]
      rw [map_pow,hz,one_pow]
    simp [h,S]
  have h3 := add_le_add h1 h2
  rw [←mul_add, hh] at h3
  simpa [S,pow_two,mul_comm] using h3

/-- Exact uniform coefficient estimate. The point z is allowed to be
different for the two sign sectors. -/
theorem linPoly_low (r a : K→ℝ) (h : ∀ i, |a i|≤|r i|)
    (z:ℂ) (hz:Complex.normSq z=1) (b:ℝ) (hb:0≤b)
    (he:∀ i, b*(r i)^2 ≤ Complex.normSq ((r i:ℂ)+(a i:ℂ)*z)) :
    b^(Fintype.card K)*((linPoly r a).coeff 0^2+(linPoly r a).coeff 1^2) ≤
      (1+(Fintype.card K:ℝ)^2)*((Fintype.card K:ℝ)+1)*
        ∑ j∈range (Fintype.card K+1),(linPoly r a).coeff j^2 := by
  let p:=linPoly r a
  let n:=Fintype.card K
  have h1 := coeff_one_bound r a h
  change |p.coeff 1|≤(n:ℝ)*|p.coeff 0| at h1
  have hs : p.coeff 1^2≤(n:ℝ)^2*p.coeff 0^2 := by
    have hsq := mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
    rw [←sq_abs (p.coeff 1), pow_two] 
    simpa [mul_pow,←pow_two] using hsq
  have hprod : b^n*p.coeff 0^2≤Complex.normSq (p.eval₂ (algebraMap ℝ ℂ) z) := by
    rw [show p.coeff 0=∏ i,r i from coeff_zero_bound _ _]
    unfold p linPoly
    have hev : (∏ i:K,(C (r i)+C (a i)*X)).eval₂ (algebraMap ℝ ℂ) z =
        ∏ i:K,((r i:ℂ)+(a i:ℂ)*z) := by
      change eval₂RingHom (algebraMap ℝ ℂ) z _ = _
      rw [map_prod]
      apply prod_congr rfl
      intro i _
      simp
    rw [hev,map_prod,←prod_pow,←show (∏ _:K,b)=b^n by simp [n],←prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _=>mul_nonneg hb (sq_nonneg _)) (fun i _=>he i)
  have hc:= cauchy_eval p n (linPoly_degree _ _) z hz
  calc
    _≤b^n*((1+(n:ℝ)^2)*p.coeff 0^2) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hb _)
    _=(1+(n:ℝ)^2)*(b^n*p.coeff 0^2) := by ring
    _≤(1+(n:ℝ)^2)*(((n:ℝ)+1)*∑ j∈range (n+1),p.coeff j^2) :=
      mul_le_mul_of_nonneg_left (hprod.trans hc) (by positivity)
    _=_ := by ring

#print axioms coeff_one_bound
#print axioms cauchy_eval
#print axioms linPoly_low
end FractalSwitch
