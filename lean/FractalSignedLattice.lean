import FractalLatticeMoment

noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace FractalSignedLattice
open FractalLatticeMoment
variable {S : Type*} [Fintype S] {r m : ℕ} [NeZero m]

abbrev Label (r:ℕ) := ZMod 2 × (Fin r→ℤ)
abbrev Torus (r m:ℕ) := ZMod 2 × Grid r m

def signedChar (g a:Torus r m):ℂ :=
  ZMod.stdAddChar (g.1*a.1)*gridChar g.2 a.2

theorem signedChar_zero (g:Torus r m):signedChar g 0=1 := by
  simp [signedChar,gridChar]

theorem signedChar_add (g a b:Torus r m) :
    signedChar g (a+b)=signedChar g a*signedChar g b := by
  simp only [signedChar,Prod.fst_add,Prod.snd_add,mul_add,AddChar.map_add_eq_mul,gridChar_add]
  ring

theorem signedChar_sum (g:Torus r m) (s:Finset S) (a:S→Torus r m):
    signedChar g (∑ i∈s,a i)=∏ i∈s,signedChar g (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signedChar_zero]
  | insert i s hi ih => simp [hi,signedChar_add,ih]

theorem signedChar_conj (g a:Torus r m):conj (signedChar g a)=signedChar g (-a) := by
  unfold signedChar
  rw [map_mul,gridChar_conj]
  congr 1
  simp only [Prod.fst_neg,mul_neg,AddChar.map_neg_eq_inv]
  rw [ZMod.stdAddChar_apply,←Circle.coe_inv_eq_conj,Circle.coe_inv]

theorem signedChar_orthogonal (a:Torus r m):
    (∑ g:Torus r m,signedChar g a) = if a=0 then 2*(m:ℂ)^r else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [signedChar,←Finset.mul_sum,←Finset.sum_mul]
  rw [gridChar_orthogonal,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 2),ZMod.card]
  by_cases h:a.1=0 <;> by_cases h':a.2=0 <;> simp [Prod.ext_iff,h,h']

def reduce (a:Label r):Torus r m := (a.1,fun j=>(a.2 j:ZMod m))

theorem reduce_sum (s:Finset S) (a:S→Label r):
    reduce (m:=m) (∑ i∈s,a i)=∑ i∈s,reduce (m:=m) (a i) := by
  apply Prod.ext
  · simp [reduce,Prod.fst_sum]
  · funext j
    simp [reduce,Prod.snd_sum,Finset.sum_apply]

theorem reduce_no_alias (a b:Label r)
    (hb:∀ j,(b.2 j-a.2 j).natAbs<m):
    reduce (m:=m) a=reduce b ↔ a=b := by
  simp only [reduce,Prod.mk.injEq,Prod.ext_iff,no_alias (m:=m) a.2 b.2 hb]

def labelSum (a:S→Label r) {n:ℕ} (u:Fin n→S):Label r:=∑ i,a (u i)

def signedWave (p:S→ℝ) (a:S→Label r) (g:Torus r m):ℂ :=
  ∑ i,(p i:ℂ)*signedChar g (reduce (a i))

theorem signedWave_power (p:S→ℝ) (a:S→Label r) (g:Torus r m) (n:ℕ) :
    signedWave p a g^n=
      ∑ u:Fin n→S,(wordWeight p u:ℂ)*signedChar g (reduce (labelSum a u)) := by
  rw [←show (∏ _:Fin n,signedWave p a g)=signedWave p a g^n by simp]
  unfold signedWave
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.prod_mul_distrib,←Complex.ofReal_prod,wordWeight,labelSum,reduce_sum,signedChar_sum]

def signedCollision (p:S→ℝ) (a:S→Label r) (n:ℕ):ℝ :=
  ∑ u:Fin n→S,∑ v:Fin n→S,
    if labelSum a u=labelSum a v then wordWeight p u*wordWeight p v else 0

theorem signed_grid_moment (p:S→ℝ) (a:S→Label r) (n:ℕ)
    (hb:∀ (u v:Fin n→S) j,((labelSum a v).2 j-(labelSum a u).2 j).natAbs<m):
    (∑ g:Torus r m,(Complex.normSq (signedWave p a g))^n) =
      (2*(m:ℝ)^r)*signedCollision p a n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  simp_rw [←map_pow,←Complex.mul_conj,signedWave_power p a _ n]
  simp only [map_sum,map_mul,Complex.conj_ofReal,signedChar_conj,Finset.sum_mul,Finset.mul_sum]
  simp_rw [mul_mul_mul_comm,←signedChar_add]
  rw [Finset.sum_comm]
  unfold signedCollision
  simp only [Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun (u v : Fin n→S)=> (2*(m:ℂ)^r) * (↑(if labelSum a u=labelSum a v then wordWeight p u*wordWeight p v else 0):ℂ))]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [←Finset.mul_sum,signedChar_orthogonal]
  have he : (reduce (m:=m) (labelSum a u)+ -reduce (labelSum a v))=0 ↔ labelSum a u=labelSum a v := by
    rw [←sub_eq_add_neg,sub_eq_zero]
    exact reduce_no_alias _ _ (hb u v)
  by_cases hh:labelSum a u=labelSum a v
  · simp [hh,he.mpr hh,Complex.ofReal_mul]; ring
  · simp [hh,not_congr he |>.mpr hh]

theorem signed_grid_diameter (p:S→ℝ) (a:S→Label r) (n D:ℕ)
    (hd:∀ i j k, ( (a i).2 k-(a j).2 k).natAbs≤D) (hm:n*D<m):
    (∑ g:Torus r m,(Complex.normSq (signedWave p a g))^n) =
      (2*(m:ℝ)^r)*signedCollision p a n := by
  apply signed_grid_moment
  intro u v j
  have h1 : (labelSum a v).2 j-(labelSum a u).2 j =
      ∑ i, ((a (v i)).2 j-(a (u i)).2 j) := by
    simp [labelSum,Prod.snd_sum,Finset.sum_apply,Finset.sum_sub_distrib]
  rw [h1]
  calc
    _≤∑ i:Fin n,((a (v i)).2 j-(a (u i)).2 j).natAbs:=Int.natAbs_sum_le _ _
    _≤∑ _:Fin n,D:=Finset.sum_le_sum fun i _=>hd _ _ _
    _=n*D:=by simp
    _<m:=hm

theorem signed_product_word (f:Multiplicative (Label r)→*ℝ)
    (a:S→Label r) {n:ℕ} (u:Fin n→S):
    f (Multiplicative.ofAdd (labelSum a u))=∏ i,f (Multiplicative.ofAdd (a (u i))) := by
  unfold labelSum
  classical
  have h (s:Finset (Fin n)): f (Multiplicative.ofAdd (∑ i∈s,a (u i)))=
      ∏ i∈s,f (Multiplicative.ofAdd (a (u i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.prod_insert hi]
        change f (Multiplicative.ofAdd (a (u i))*Multiplicative.ofAdd (∑ j∈s,a (u j)))=_
        rw [map_mul,ih]
  exact h univ

/-- The common nonzero spectral factor cancels in every length-n
multiplicative collision; negative signs are retained as torsion. -/
theorem signedCollision_product (p:S→ℝ) (E:S→ℝ) (a:S→Label r)
    (f:Multiplicative (Label r)→*ℝ) (hf:Function.Injective f)
    (c:ℝ) (hc:c≠0)
    (ha:∀ i,p i≠0→E i=c*f (Multiplicative.ofAdd (a i))) (n:ℕ) :
    signedCollision p a n=
      ∑ u:Fin n→S,∑ v:Fin n→S,
        if (∏ i,E (u i))=(∏ i,E (v i)) then wordWeight p u*wordWeight p v else 0 := by
  unfold signedCollision
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h0:wordWeight p u=0
  · simp [h0]
  by_cases h1:wordWeight p v=0
  · simp [h1]
  have hp (w:Fin n→S) (hw:wordWeight p w≠0):
      (∏ i,E (w i))=c^n*f (Multiplicative.ofAdd (labelSum a w)) := by
    rw [signed_product_word f a w,←show (∏ _:Fin n,c)=c^n by simp,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact ha _ (Finset.prod_ne_zero_iff.mp hw i hi)
  have h : (∏ i,E (u i))=(∏ i,E (v i)) ↔ labelSum a u=labelSum a v := by
    rw [hp u h0,hp v h1,mul_right_inj' (pow_ne_zero _ hc)]
    exact hf.eq_iff.trans Multiplicative.ofAdd.injective.eq_iff
  simp [h]

section Spectral
open FractalRankReturn FractalProduct FractalRowLimit
variable {V:Type*} [Fintype V] [DecidableEq V]

/-- Exact actual Cesàro return on a signed multiplicative lattice,
with a possible common spectral factor. 2m^r characters suffice. -/
theorem signed_return_grid (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) (a:V→Label r)
    (f:Multiplicative (Label r)→*ℝ) (hf:Function.Injective f) (c:ℝ) (hc:c≠0)
    (ha:∀ i,visibleLaw B hB x i≠0→hB.eigenvalues i=c*f (Multiplicative.ofAdd (a i)))
    (n D:ℕ) (hd:∀ i j k,((a i).2 k-(a j).2 k).natAbs≤D) (hm:n*D<m):
    row B hB (fun _:Fin n=>x) (fun _=>x)=
      (1-weight B hB x^n)^2+
      weight B hB x^(2*n) *
      ((∑ g:Torus r m,(Complex.normSq (signedWave (visibleLaw B hB x) a g))^n)/(2*(m:ℝ)^r)) := by
  rw [repeated_return_collision B hB x hw n,signed_grid_diameter _ _ n D hd hm]
  have hdiv:2*(m:ℝ)^r≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast (NeZero.ne m)))
  rw [mul_div_cancel_left₀ _ hdiv]
  congr 1
  congr 1
  rw [signedCollision_product _ _ _ f hf c hc ha]
  rfl
end Spectral

#print axioms signedChar_zero
#print axioms signedChar_add
#print axioms signedChar_sum
#print axioms signedChar_conj
#print axioms signedChar_orthogonal
#print axioms reduce_sum
#print axioms reduce_no_alias
#print axioms signedWave_power
#print axioms signed_grid_moment
#print axioms signed_grid_diameter
#print axioms signed_product_word
#print axioms signedCollision_product
#print axioms signed_return_grid

section RankOne

def signTwo (s:ZMod 2):ℝ := if s=0 then 1 else -1

theorem signTwo_add (s t:ZMod 2):signTwo (s+t)=signTwo s*signTwo t := by
  have h : ∀ s:ZMod 2,s=0∨s=1 := by decide
  rcases h s with hs|hs <;> rcases h t with ht|ht <;> subst s <;> subst t <;> simp [signTwo,show (1:ZMod 2)+1=0 by decide]

theorem signTwo_abs (s:ZMod 2):|signTwo s|=1 := by
  by_cases h:s=0 <;> simp [signTwo,h]

theorem signTwo_injective : Function.Injective signTwo := by
  intro s t h
  have hh : ∀ s:ZMod 2,s=0∨s=1 := by decide
  rcases hh s with hs|hs <;> rcases hh t with ht|ht <;> subst s <;> subst t <;> simp [signTwo] at h ⊢ <;> norm_num at h

def rankOneHom (b:ℝ) (hb:1<b):Multiplicative (Label 1)→*ℝ where
  toFun s:=signTwo s.toAdd.1*b^(s.toAdd.2 0)
  map_one':=by change signTwo 0*b^(0:ℤ)=1; simp [signTwo]
  map_mul' s t:=by
    change signTwo (s.toAdd.1+t.toAdd.1)*b^(s.toAdd.2 0+t.toAdd.2 0)=
      (signTwo s.toAdd.1*b^(s.toAdd.2 0))*(signTwo t.toAdd.1*b^(t.toAdd.2 0))
    rw [signTwo_add,zpow_add₀ (by linarith: b≠0)]
    ring

theorem rankOneHom_injective (b:ℝ) (hb:1<b):Function.Injective (rankOneHom b hb) := by
  intro s t h
  change signTwo s.toAdd.1*b^(s.toAdd.2 0)=signTwo t.toAdd.1*b^(t.toAdd.2 0) at h
  have ha:=congrArg abs h
  simp only [abs_mul,signTwo_abs,one_mul,abs_zpow,abs_of_pos (show 0<b by linarith)] at ha
  have he := (zpow_right_strictMono₀ hb).injective ha
  rw [he] at h
  have hs:=signTwo_injective (mul_right_cancel₀ (ne_of_gt (zpow_pos (show 0<b by linarith) _)) h)
  apply Multiplicative.toAdd.injective
  apply Prod.ext hs
  funext j
  rw [Fin.eq_zero j]
  exact he

def triLabel (b E:ℝ):Label 1 :=
  ((if E<0 then 1 else 0),fun _=>if E=b then 1 else 0)

theorem triLabel_eval (b:ℝ) (hb:1<b) (E:ℝ) (h:E=b∨E=1∨E= -1):
    E=rankOneHom b hb (Multiplicative.ofAdd (triLabel b E)) := by
  rcases h with h|h|h <;> subst E
  · simp [rankOneHom,triLabel,signTwo,show ¬b<0 by linarith]
  · simp [rankOneHom,triLabel,signTwo,show (1:ℝ)≠b by linarith]
  · simp [rankOneHom,triLabel,signTwo,show (-1:ℝ)≠b by linarith]

theorem triLabel_diameter (b E F:ℝ) (k:Fin 1) :
    ((triLabel b E).2 k-(triLabel b F).2 k).natAbs≤1 := by
  unfold triLabel
  dsimp only
  split_ifs <;> norm_num

open FractalRankReturn FractalProduct FractalRowLimit
variable {V:Type*} [Fintype V] [DecidableEq V]

/-- C4-type three-level spectra require only 2(n+1) Fourier evaluations.
The eigenvalue hypothesis allows any multiplicities (and invisible zeros). -/
theorem tri_return_grid (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) (b:ℝ) (hb:1<b)
    (he:∀ i,visibleLaw B hB x i≠0→hB.eigenvalues i=b∨hB.eigenvalues i=1∨hB.eigenvalues i= -1)
    (n:ℕ):
    row B hB (fun _:Fin n=>x) (fun _=>x)=
      (1-weight B hB x^n)^2+
      weight B hB x^(2*n) *
      ((∑ g:Torus 1 (n+1),(Complex.normSq (signedWave (visibleLaw B hB x)
        (fun i=>triLabel b (hB.eigenvalues i)) g))^n)/(2*(n+1:ℕ))) := by
  haveI : NeZero (n+1):=⟨by omega⟩
  have ha:∀ i,visibleLaw B hB x i≠0→
      hB.eigenvalues i=1*rankOneHom b hb (Multiplicative.ofAdd (triLabel b (hB.eigenvalues i))) := by
    intro i hi
    rw [one_mul]
    exact triLabel_eval b hb _ (he i hi)
  have h:=signed_return_grid (m:=n+1) B hB x hw (fun i=>triLabel b (hB.eigenvalues i))
      (rankOneHom b hb) (rankOneHom_injective b hb) 1 one_ne_zero ha n 1
      (fun i j k=>triLabel_diameter b _ _ k) (by omega)
  simpa using h

end RankOne

#print axioms signTwo_add
#print axioms signTwo_abs
#print axioms signTwo_injective
#print axioms rankOneHom_injective
#print axioms triLabel_eval
#print axioms triLabel_diameter
#print axioms tri_return_grid
end FractalSignedLattice
