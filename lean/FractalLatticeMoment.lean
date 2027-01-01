import FractalCharacteristicPeak
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace FractalLatticeMoment
variable {S : Type*} [Fintype S] {r m : ℕ} [NeZero m]

abbrev Grid (r m : ℕ) := Fin r → ZMod m

def gridChar (g a : Grid r m) : ℂ :=
  ∏ j, ZMod.stdAddChar (g j * a j)

theorem gridChar_add (g a b : Grid r m) :
    gridChar g (a+b) = gridChar g a * gridChar g b := by
  unfold gridChar
  simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem gridChar_sum (g : Grid r m) (s : Finset S) (a : S → Grid r m) :
    gridChar g (∑ i ∈ s, a i) = ∏ i ∈ s, gridChar g (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gridChar]
  | insert i s hi ih => simp [hi, gridChar_add, ih]

theorem gridChar_conj (g a : Grid r m) :
    conj (gridChar g a) = gridChar g (-a) := by
  unfold gridChar
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Pi.neg_apply, mul_neg]
  rw [AddChar.map_neg_eq_inv]
  rw [ZMod.stdAddChar_apply, ←Circle.coe_inv_eq_conj, Circle.coe_inv]

theorem gridChar_orthogonal (a : Grid r m) :
    (∑ g : Grid r m, gridChar g a) = if a = 0 then (m:ℂ)^r else 0 := by
  unfold gridChar
  rw [← Fintype.prod_sum (fun j (x:ZMod m)=>ZMod.stdAddChar (x*a j))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  by_cases h:a=0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra! he
      apply h
      funext j
      exact he j
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

def reduced (a : S → Fin r → ℤ) : S → Grid r m := fun i j => (a i j : ZMod m)

def wordLabel (a : S → Fin r → ℤ) {n : ℕ} (u : Fin n → S) : Fin r → ℤ :=
  ∑ i, a (u i)

theorem wordLabel_reduced (a : S → Fin r → ℤ) {n : ℕ} (u : Fin n → S) :
    (∑ i, reduced (m:=m) a (u i)) = fun j => ((wordLabel a u j:ℤ):ZMod m) := by
  funext j
  simp [wordLabel, reduced, Finset.sum_apply]

theorem no_alias (a b : Fin r → ℤ)
    (hb : ∀ j, (b j-a j).natAbs < m) :
    (fun j => (a j : ZMod m)) = (fun j => (b j : ZMod m)) ↔ a=b := by
  constructor
  · intro h
    funext j
    have he : (a j : ZMod m) = (b j : ZMod m) := congrFun h j
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (a j) (b j) m).mp he
    have hz : b j-a j=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hb j)
    omega
  · intro h; rw [h]

def wordWeight (p : S → ℝ) {n : ℕ} (u : Fin n → S) : ℝ := ∏ i,p (u i)

def gridWave (p : S → ℝ) (a : S → Fin r → ℤ) (g : Grid r m) : ℂ :=
  ∑ i,(p i:ℂ)*gridChar g (reduced a i)

theorem wave_power (p : S → ℝ) (a : S → Fin r → ℤ) (g : Grid r m) (n : ℕ) :
    gridWave p a g ^ n =
      ∑ u : Fin n → S, (wordWeight p u:ℂ)*gridChar g (fun j => (wordLabel a u j:ZMod m)) := by
  rw [←show (∏ _:Fin n,gridWave p a g)=gridWave p a g^n by simp]
  unfold gridWave
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.prod_mul_distrib,←Complex.ofReal_prod,wordWeight,←wordLabel_reduced a u,gridChar_sum]

def latticeCollision (p : S → ℝ) (a : S → Fin r → ℤ) (n : ℕ) : ℝ :=
  ∑ u : Fin n → S, ∑ v : Fin n → S,
    if wordLabel a u=wordLabel a v then wordWeight p u*wordWeight p v else 0

theorem grid_moment_exact (p : S → ℝ) (a : S → Fin r → ℤ) (n : ℕ)
    (hb : ∀ (u v : Fin n→S) j, (wordLabel a v j-wordLabel a u j).natAbs < m) :
    (∑ g:Grid r m,(Complex.normSq (gridWave p a g))^n) =
      (m:ℝ)^r*latticeCollision p a n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp_rw [←map_pow,←Complex.mul_conj,wave_power p a _ n]
  simp only [map_sum,map_mul,Complex.conj_ofReal,gridChar_conj,Finset.sum_mul,Finset.mul_sum]
  simp_rw [mul_mul_mul_comm,←gridChar_add]
  rw [Finset.sum_comm]
  unfold latticeCollision
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun (u v : Fin n→S)=> (m:ℂ)^r * (↑(if wordLabel a u=wordLabel a v then wordWeight p u*wordWeight p v else 0):ℂ))]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [←Finset.mul_sum,gridChar_orthogonal]
  have he : ((fun j=> (wordLabel a u j:ZMod m))+
      -(fun j=> (wordLabel a v j:ZMod m)))=0 ↔ wordLabel a u=wordLabel a v := by
    rw [←sub_eq_add_neg,sub_eq_zero]
    exact no_alias (m:=m) _ _ (hb u v)
  by_cases hh:wordLabel a u=wordLabel a v
  · simp [hh,he.mpr hh,Complex.ofReal_mul]; ring
  · simp [hh,not_congr he |>.mpr hh]

/-- An explicit alias-free grid size using the coordinate diameter of the
single-step support, rather than inspecting any pair of length-n words. -/
theorem grid_moment_diameter (p : S→ℝ) (a:S→Fin r→ℤ) (n D:ℕ)
    (hd:∀ i j k, (a i k-a j k).natAbs≤D) (hm:n*D<m) :
    (∑ g:Grid r m,(Complex.normSq (gridWave p a g))^n) =
      (m:ℝ)^r*latticeCollision p a n := by
  apply grid_moment_exact
  intro u v j
  have h1 : wordLabel a v j-wordLabel a u j=
      ∑ i, (a (v i) j-a (u i) j) := by simp [wordLabel,Finset.sum_apply,Finset.sum_sub_distrib]
  rw [h1]
  calc
    _≤∑ i:Fin n,(a (v i) j-a (u i) j).natAbs:=Int.natAbs_sum_le _ _
    _≤∑ _:Fin n,D:=Finset.sum_le_sum fun i _=>hd _ _ _
    _=n*D:=by simp
    _<m:=hm

theorem product_hom_word (f: Multiplicative (Fin r→ℤ) →* ℝ)
    (a:S→Fin r→ℤ) {n:ℕ} (u:Fin n→S) :
    f (Multiplicative.ofAdd (wordLabel a u)) =
      ∏ i, f (Multiplicative.ofAdd (a (u i))) := by
  unfold wordLabel
  classical
  have h (s:Finset (Fin n)) : f (Multiplicative.ofAdd (∑ i∈s,a (u i))) =
      ∏ i∈s, f (Multiplicative.ofAdd (a (u i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.prod_insert hi]
        change f (Multiplicative.ofAdd (a (u i))*Multiplicative.ofAdd (∑ j∈s,a (u j)))=_
        rw [map_mul,ih]
  exact h univ

/-- A multiplicative lattice representation of nonzero visible energies
is enough to transfer the finite Fourier grid formula to actual spectral
products. Injectivity excludes accidental multiplicative relations. -/
theorem latticeCollision_product (p:S→ℝ) (E:S→ℝ) (a:S→Fin r→ℤ)
    (f:Multiplicative (Fin r→ℤ)→*ℝ) (hf:Function.Injective f)
    (ha:∀ i,p i≠0→ f (Multiplicative.ofAdd (a i))=E i) (n:ℕ) :
    latticeCollision p a n =
      ∑ u:Fin n→S,∑ v:Fin n→S,
       if (∏ i,E (u i))=(∏ i,E (v i)) then wordWeight p u*wordWeight p v else 0 := by
  unfold latticeCollision
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h0:wordWeight p u=0
  · simp [h0]
  by_cases h1:wordWeight p v=0
  · simp [h1]
  have hp (w:Fin n→S) (hw:wordWeight p w≠0) :
      f (Multiplicative.ofAdd (wordLabel a w)) = ∏ i,E (w i) := by
    rw [product_hom_word f a w]
    apply Finset.prod_congr rfl
    intro i hi
    exact ha _ (Finset.prod_ne_zero_iff.mp hw i hi)
  have h : (∏ i,E (u i))=(∏ i,E (v i)) ↔ wordLabel a u=wordLabel a v := by
    rw [←hp u h0,←hp v h1]
    exact hf.eq_iff.trans Multiplicative.ofAdd.injective.eq_iff
  simp [h]

section Spectral
open FractalRankReturn FractalProduct FractalRowLimit
variable {V:Type*} [Fintype V] [DecidableEq V]

/-- Exact alias-free finite-grid formula for the genuine repeated-vertex
Cesàro return, whenever visible nonzero spectral energies admit a faithful
integer lattice representation. No approximation or sample enumeration. -/
theorem spectral_return_grid (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) (a:V→Fin r→ℤ)
    (f:Multiplicative (Fin r→ℤ)→*ℝ) (hf:Function.Injective f)
    (ha:∀ i,visibleLaw B hB x i≠0→ f (Multiplicative.ofAdd (a i))=hB.eigenvalues i)
    (n D:ℕ) (hd:∀ i j k,(a i k-a j k).natAbs≤D) (hm:n*D<m) :
    row B hB (fun _:Fin n=>x) (fun _=>x) =
      (1-weight B hB x^n)^2 +
       weight B hB x^(2*n) * ((∑ g:Grid r m,(Complex.normSq (gridWave (visibleLaw B hB x) a g))^n)/(m:ℝ)^r) := by
  rw [repeated_return_collision B hB x hw n,grid_moment_diameter _ _ n D hd hm]
  have hdiv:(m:ℝ)^r≠0:=pow_ne_zero _ (by exact_mod_cast (NeZero.ne m))
  rw [mul_div_cancel_left₀ _ hdiv]
  congr 1
  congr 1
  rw [latticeCollision_product _ _ _ f hf ha]
  rfl
end Spectral

#print axioms spectral_return_grid
#print axioms gridChar_add
#print axioms gridChar_sum
#print axioms gridChar_conj
#print axioms gridChar_orthogonal
#print axioms wordLabel_reduced
#print axioms no_alias
#print axioms wave_power
#print axioms grid_moment_exact
#print axioms grid_moment_diameter
#print axioms product_hom_word
#print axioms latticeCollision_product
end FractalLatticeMoment
