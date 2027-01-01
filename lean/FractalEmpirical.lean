import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact finite product-probability moments and empirical concentration.
This avoids any appeal to an unformalized law of large numbers. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalEmpirical
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def prob (p:V→ℝ) (w:K→V) : ℝ := ∏ i,p (w i)
def expect (p:V→ℝ) (f:(K→V)→ℝ) : ℝ := ∑ w,prob p w*f w
def mass (p:V→ℝ) (E:Set (K→V)) : ℝ :=
    expect p (fun w=>if w∈E then 1 else 0)
def indicator (v:V) (x:V) : ℝ := if x=v then 1 else 0
def centered (p:V→ℝ) (v:V) (x:V) : ℝ := indicator v x-p v

theorem prob_nonneg (p:V→ℝ) (hp:∀ v,0≤p v) (w:K→V) : 0≤prob p w :=
  Finset.prod_nonneg (fun _ _=>hp _)

theorem expect_product (p:V→ℝ) (f:K→V→ℝ) :
    expect p (fun w=>∏ i,f i (w i)) = ∏ i,∑ v,p v*f i v := by
  unfold expect prob
  simp_rw [←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i v=>p v*f i v)).symm

theorem expect_one (p:V→ℝ) (hp:∑ v,p v=1) :
    expect (K:=K) p (fun _=>1)=1 := by
  have h:=expect_product (K:=K) p (fun _ _=>1)
  simpa [hp] using h

theorem expect_nonneg (p:V→ℝ) (hp:∀ v,0≤p v) (f:(K→V)→ℝ)
    (hf:∀ w,0≤f w) : 0≤expect p f :=
  Finset.sum_nonneg (fun _ _=>mul_nonneg (prob_nonneg p hp _) (hf _))

theorem expect_mono (p:V→ℝ) (hp:∀ v,0≤p v) (f g:(K→V)→ℝ)
    (h:∀ w,f w≤g w) : expect p f≤expect p g :=
  Finset.sum_le_sum (fun _ _=>mul_le_mul_of_nonneg_left (h _) (prob_nonneg p hp _))

theorem expect_const_mul (p:V→ℝ) (c:ℝ) (f:(K→V)→ℝ) :
    expect p (fun w=>c*f w)=c*expect p f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  ring

theorem expect_sum {I:Type*} [Fintype I] (p:V→ℝ) (f:I→(K→V)→ℝ) :
    expect p (fun w=>∑ j,f j w)=∑ j,expect p (f j) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem mass_nonneg (p:V→ℝ) (hp:∀ v,0≤p v) (E:Set (K→V)) :
    0≤mass p E := expect_nonneg p hp _ (fun _=>by split_ifs <;> norm_num)

theorem mass_le_one (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1) (E:Set (K→V)) :
    mass p E≤1 := by
  rw [←expect_one (K:=K) p hs]
  exact expect_mono p hp _ _ (fun _=>by split_ifs <;> norm_num)

theorem mass_compl (p:V→ℝ) (hs:∑ v,p v=1) (E:Set (K→V)) :
    mass p Eᶜ=1-mass p E := by
  have he : mass p E + mass p Eᶜ = expect (K:=K) p (fun _=>1) := by
    unfold mass expect
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases h:w∈E <;> simp [h]
  rw [expect_one p hs] at he
  linarith

theorem centered_mean (p:V→ℝ) (hs:∑ v,p v=1) (v:V) :
    ∑ x,p x*centered p v x=0 := by
  unfold centered
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul]
  rw [Finset.sum_eq_single v]
  · simp [indicator]
  · intro b hb h
    simp [indicator,h]
  · simp

theorem centered_second (p:V→ℝ) (hs:∑ v,p v=1) (v:V) :
    ∑ x,p x*(centered p v x)^2=p v*(1-p v) := by
  have h (x:V) : p x*(centered p v x)^2 =
      p x*indicator v x*(1-2*p v)+p x*(p v)^2 := by
    unfold centered
    by_cases he:x=v <;> simp [indicator,he] <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,hs,one_mul]
  rw [Finset.sum_eq_single v]
  · simp [indicator]; ring
  · intro b hb h
    simp [indicator,h]
  · simp

theorem coordinate_expect (p:V→ℝ) (hs:∑ v,p v=1) (i:K) (f:V→ℝ) :
    expect (K:=K) p (fun w=>f (w i))=∑ v,p v*f v := by
  have he (w:K→V) : (∏ j,if j=i then f (w j) else 1)=f (w i) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j hj h; simp [h]
    · simp
  have h:=expect_product p (fun j v=>if j=i then f v else 1)
  simp_rw [he] at h
  rw [h,Finset.prod_eq_single i]
  · simp
  · intro j hj h; simp [h,hs]
  · simp

theorem distinct_coordinate_expect (p:V→ℝ) (hs:∑ v,p v=1)
    (i j:K) (hne:i≠j) (f g:V→ℝ) :
    expect (K:=K) p (fun w=>f (w i)*g (w j)) =
      (∑ v,p v*f v)*(∑ v,p v*g v) := by
  have he (w:K→V) : (∏ k,if k=i then f (w k) else if k=j then g (w k) else 1)=
      f (w i)*g (w j) := by
    rw [←Finset.mul_prod_erase _ _ (mem_univ i)]
    have h : (∏ k∈univ.erase i, if k=i then f (w k) else if k=j then g (w k) else 1)=g (w j) := by
      rw [Finset.prod_eq_single j]
      · simp [Ne.symm hne]
      · intro k hk hkj
        have hki := (Finset.mem_erase.mp hk).1
        simp [hki,hkj]
      · simp [hne,Ne.symm hne]
    simp [h]
  have h:=expect_product p (fun k v=>if k=i then f v else if k=j then g v else 1)
  simp_rw [he] at h
  rw [h,←Finset.mul_prod_erase _ _ (mem_univ i)]
  have hh : (∏ k∈univ.erase i, ∑ v, p v*(if k=i then f v else if k=j then g v else 1)) =
      ∑ v,p v*g v := by
    rw [Finset.prod_eq_single j]
    · simp [Ne.symm hne]
    · intro k hk hkj
      have hki := (Finset.mem_erase.mp hk).1
      simp [hki,hkj,hs]
    · simp [hne,Ne.symm hne]
  rw [hh]
  simp

theorem centered_pair (p:V→ℝ) (hs:∑ v,p v=1) (v:V) (i j:K) :
    expect (K:=K) p (fun w=>centered p v (w i)*centered p v (w j)) =
       if i=j then p v*(1-p v) else 0 := by
  by_cases h:i=j
  · subst j
    simp only [ite_true,←pow_two]
    exact (coordinate_expect p hs i (fun a=>(centered p v a)^2)).trans (centered_second p hs v)
  · rw [if_neg h,distinct_coordinate_expect p hs i j h,centered_mean p hs v,zero_mul]

def centeredSum (p:V→ℝ) (v:V) (w:K→V) : ℝ := ∑ i,centered p v (w i)

theorem variance_sum (p:V→ℝ) (hs:∑ v,p v=1) (v:V) :
    expect (K:=K) p (fun w=>(centeredSum p v w)^2) =
      (Fintype.card K:ℝ)*(p v*(1-p v)) := by
  have h : (fun w:K→V=>(centeredSum p v w)^2) =
       (fun w=>∑ i,∑ j,centered p v (w i)*centered p v (w j)) := by
    funext w
    unfold centeredSum
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [h,expect_sum]
  simp_rw [expect_sum,centered_pair p hs v]
  simp

def empirical (v:V) (w:K→V) : ℝ :=
    (∑ i,indicator v (w i))/(Fintype.card K:ℝ)

theorem empirical_deviation (p:V→ℝ) (v:V) (w:K→V) (hn:Fintype.card K≠0) :
    empirical v w-p v=centeredSum p v w/(Fintype.card K:ℝ) := by
  unfold empirical centeredSum centered
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (Fintype.card K:ℝ)≠0 := by exact_mod_cast hn
  field_simp

theorem variance_empirical (p:V→ℝ) (hs:∑ v,p v=1) (v:V) (hn:Fintype.card K≠0) :
    expect (K:=K) p (fun w=>(empirical v w-p v)^2) =
       p v*(1-p v)/(Fintype.card K:ℝ) := by
  simp_rw [empirical_deviation p v _ hn,div_pow,div_eq_mul_inv,mul_comm (_^2)]
  rw [expect_const_mul,variance_sum p hs v]
  have h : (Fintype.card K:ℝ)≠0 := by exact_mod_cast hn
  field_simp

/-- A genuine finite product-law Chebyshev bound, for every alphabet and slot count. -/
theorem empirical_chebyshev (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (v:V) (hn:Fintype.card K≠0) (ε:ℝ) (hε:0<ε) :
    mass (K:=K) p {w | ε≤|empirical v w-p v|} ≤
      p v*(1-p v)/((Fintype.card K:ℝ)*ε^2) := by
  have hbound : expect (K:=K) p (fun w=>if ε≤|empirical v w-p v| then 1 else 0) ≤
      expect (K:=K) p (fun w=>(ε^2)⁻¹*(empirical v w-p v)^2) := by
    apply expect_mono p hp
    intro w
    by_cases h:ε≤|empirical v w-p v|
    · simp only [if_pos h]
      have hh : ε^2≤(empirical v w-p v)^2 := by nlinarith [abs_nonneg (empirical v w-p v),sq_abs (empirical v w-p v)]
      calc
        1=(ε^2)⁻¹*ε^2 := by field_simp
        _≤_:=mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg _))
    · simp [h]; positivity
  change mass p _ ≤ _
  unfold mass
  simp only [Set.mem_setOf_eq]
  calc
    _≤_:=hbound
    _=(ε^2)⁻¹*(p v*(1-p v)/(Fintype.card K:ℝ)) := by
      rw [expect_const_mul,variance_empirical p hs v hn]
    _=_:=by ring

#print axioms expect_product
#print axioms expect_one
#print axioms mass_compl
#print axioms centered_mean
#print axioms centered_second
#print axioms coordinate_expect
#print axioms distinct_coordinate_expect
#print axioms centered_pair
#print axioms variance_sum
#print axioms empirical_deviation
#print axioms variance_empirical
#print axioms empirical_chebyshev
end FractalEmpirical
