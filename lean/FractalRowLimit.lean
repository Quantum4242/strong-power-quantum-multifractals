import FractalPhysicalLimit
import FractalCoarse

/-! Normalized physical rows, including visible zero modes.
The strong-power return concentrates when the nonzero projector
loses any mass at the initial vertex. -/
noncomputable section
open Finset Classical Filter MeasureTheory Set
open scoped BigOperators Topology Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace FractalRowLimit
open FractalHaar FractalHaarPhysical FractalBridge FractalSpectral FractalPhysicalLimit
open FractalPhysical FractalProduct FractalCesaro FractalMixtureLimit FractalEmpirical
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def row (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:K→V) : ℝ :=
  Complex.normSq ((if x=y then 1 else 0) -
    ∏ i,qEntry hB.eigenvalues (specBasis B hB) (x i) (y i)) +
    ∫ g,Complex.normSq (∏ i,localReadout hB.eigenvalues (specBasis B hB) g (x i) (y i))
      ∂μ hB.eigenvalues

theorem row_tendsto (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:K→V) :
    Tendsto (fun T:ℝ => avg (fun t => (Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj B) t x y):ℂ)) T) atTop
      (𝓝 (row B hB x y:ℂ)) := by
  rw [row,Complex.ofReal_add,←integral_complex_ofReal]
  exact all_hermitian_haar B hB x y

theorem row_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:K→V) : 0≤row B hB x y :=
  add_nonneg (Complex.normSq_nonneg _) (integral_nonneg fun _=>Complex.normSq_nonneg _)

theorem strong_hermitian (B:Matrix V V ℂ) (hB:B.IsHermitian) :
    star (strongAdj (K:=K) B) = strongAdj B := by
  unfold strongAdj
  rw [star_sub,star_one]
  congr 1
  ext x y
  change conj (∏ i,B (y i) (x i))=∏ i,B (x i) (y i)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact congrFun (congrFun hB (x i)) (y i)

theorem time_row_sum (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:K→V) (t:ℝ) :
    (∑ y, (Complex.normSq (CyclePilotMatrix.evolution (strongAdj B) t x y):ℂ))=1 := by
  have h:=FractalCoarse.evolution_unitary (strongAdj (K:=K) B) (strong_hermitian B hB) t
  have hxx:=congrArg (fun M:Matrix (K→V) (K→V) ℂ=>M x x) h
  simpa [FractalCoarse.evolution,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj] using hxx

theorem row_sum (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:K→V) :
    ∑ y,row B hB x y=1 := by
  have ht:=tendsto_finsetSum (univ:Finset (K→V)) (fun y _=>row_tendsto B hB x y)
  have he : ∀ T:ℝ, 0<T → (∑ y,avg (fun t=>(Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj B) t x y):ℂ)) T)=1 := by
    intro T hT
    unfold avg
    rw [←Finset.mul_sum,←intervalIntegral.integral_finsetSum]
    · simp_rw [time_row_sum B hB x]
      simp [intervalIntegral.integral_const,Complex.real_smul,
        Complex.ofReal_ne_zero.mpr (ne_of_gt hT)]
    · intro y hy
      apply Continuous.intervalIntegrable
      simp_rw [physical_amp B (specBasis B hB) hB.eigenvalues (spec_decomposition B hB)]
      exact Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp
        (continuous_finsetSum _ (fun a _=>continuous_const.mul (continuous_phase _))))
  have hc : Tendsto (fun T:ℝ=> ∑ y,avg (fun t=>(Complex.normSq
       (CyclePilotMatrix.evolution (strongAdj B) t x y):ℂ)) T) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (he T hT).symm
  exact_mod_cast tendsto_nhds_unique ht hc

def weight (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) : ℝ :=
    (qEntry hB.eigenvalues (specBasis B hB) x x).re

theorem weight_cast (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) :
    (weight B hB x:ℂ)=qEntry hB.eigenvalues (specBasis B hB) x x := by
  have h:=FractalNormalization.canonical_row_mass B hB 1 x
  rw [←h]
  unfold weight
  rw [←h,←Complex.ofReal_sum,Complex.ofReal_re]
  
theorem weight_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) : 0≤weight B hB x := by
  have h:=congrArg Complex.re (FractalNormalization.canonical_row_mass B hB 1 x)
  rw [←Complex.ofReal_sum,Complex.ofReal_re] at h
  rw [weight,←h]
  exact Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)

/-- The exact visible-zero obstruction gives a return lower bound,
valid at every depth, without any large-time arithmetic approximation. -/
theorem repeated_return_lower (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (n:ℕ) :
    (1-weight B hB x^n)^2≤row B hB (fun _:Fin n=>x) (fun _=>x) := by
  unfold row
  simp only [ite_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←weight_cast B hB x,←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.normSq_ofReal]
  rw [pow_two]
  exact le_add_of_nonneg_right (integral_nonneg fun _=>Complex.normSq_nonneg _)

theorem return_le_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:K→V) :
    row B hB x y≤1 := by
  rw [←row_sum B hB x]
  exact Finset.single_le_sum (fun j _=>row_nonneg B hB x j) (mem_univ y)

theorem repeated_return_tends_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:weight B hB x<1) :
    Tendsto (fun n:ℕ=>row B hB (fun _:Fin n=>x) (fun _=>x)) atTop (𝓝 1) := by
  have hpow:=tendsto_pow_atTop_nhds_zero_of_lt_one (weight_nonneg B hB x) hw
  have hlow : Tendsto (fun n:ℕ=>(1-weight B hB x^n)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1)).sub hpow).pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (repeated_return_lower B hB x) (fun _=>return_le_one B hB _ _)

theorem q_row_square (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) :
    (∑ y,Complex.normSq (qEntry hB.eigenvalues (specBasis B hB) x y))=weight B hB x := by
  have h:=congrArg Complex.re (FractalNormalization.canonical_row_mass B hB 1 x)
  rw [←Complex.ofReal_sum,Complex.ofReal_re] at h
  unfold weight
  rw [←h]
  apply Finset.sum_congr rfl
  intro y hy
  congr 1
  unfold localReadout qEntry
  apply Finset.sum_congr rfl
  intro a ha
  simp

theorem weight_le_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) :
    weight B hB x≤1 := by
  have h : Complex.normSq (qEntry hB.eigenvalues (specBasis B hB) x x)≤weight B hB x := by
    rw [←q_row_square]
    exact Finset.single_le_sum (fun _ _=>Complex.normSq_nonneg _) (mem_univ x)
  rw [←weight_cast,Complex.normSq_ofReal] at h
  nlinarith

theorem invisible_of_weight_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:weight B hB x=1) : invisible B hB x := by
  intro y
  by_cases hy:x=y
  · subst y; rw [←weight_cast,hw]; simp
  · rw [if_neg hy]
    have h:=q_row_square B hB x
    have hxx : Complex.normSq (qEntry hB.eigenvalues (specBasis B hB) x x)=1 := by
      rw [←weight_cast,hw]; simp
    have hlim : Complex.normSq (qEntry hB.eigenvalues (specBasis B hB) x y) +
        Complex.normSq (qEntry hB.eigenvalues (specBasis B hB) x x)≤weight B hB x := by
      rw [←q_row_square]
      have hsub:=Finset.sum_le_sum_of_subset_of_nonneg
        (show ({y,x}:Finset V)⊆univ from subset_univ _) 
        (f:=fun z=>Complex.normSq (qEntry hB.eigenvalues (specBasis B hB) x z))
        (fun _ _ _=>Complex.normSq_nonneg _)
      simpa [hy,Ne.symm hy] using hsub
    rw [hw,hxx] at hlim
    exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))

/-- TV bound from a single event, for arbitrary two finite probability rows. -/
theorem point_tv_bounds {W:Type*} [Fintype W] (R S:W→ℝ)
    (hR:∀ w,0≤R w) (hS:∀ w,0≤S w) (hR1:∑ w,R w=1) (hS1:∑ w,S w=1) (w:W) :
    R w-S w ≤ (∑ w',|R w'-S w'|)/2 ∧ (∑ w',|R w'-S w'|)/2≤1 := by
  classical
  have he : (∑ z,|R z-S z|)=2-2*∑ z,min (R z) (S z) := by
    have hh (z:W) : |R z-S z|=R z+S z-2*min (R z) (S z) := by
      rcases le_total (R z) (S z) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
    simp_rw [hh,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [hR1,hS1]; ring
  have hmin : 0≤∑ z,min (R z) (S z) :=
    Finset.sum_nonneg (fun z _=>le_min (hR z) (hS z))
  have hbound : (∑ z,min (R z) (S z))≤1-R w+S w := by
    rw [←Finset.sum_erase_add _ _ (mem_univ w)]
    have h1 := Finset.sum_erase_add univ R (mem_univ w)
    rw [hR1] at h1
    have h2 : (∑ z∈univ.erase w,min (R z) (S z))≤∑ z∈univ.erase w,R z :=
      Finset.sum_le_sum (fun _ _=>min_le_left _ _)
    linarith [min_le_right (R w) (S w)]
  rw [he]
  constructor <;> linarith

theorem point_tv_row_bounds (B:Matrix V V ℂ) (hB:B.IsHermitian) (x w:K→V)
    (u:V→ℝ) (hu:∀ y,0≤u y) (hu1:∑ y,u y=1) :
    row B hB x w-prob u w≤totalVariation (row B hB x) (prob u) ∧
      totalVariation (row B hB x) (prob u)≤1 := by
  have hs : ∑ w:K→V,prob u w=1 := by
    simpa [FractalEmpirical.expect] using expect_one (K:=K) u hu1
  exact point_tv_bounds (row B hB x) (prob u)
    (row_nonneg B hB _) (prob_nonneg u hu) (row_sum B hB _) hs w

/-- A genuine visible-zero mode forces TV from uniform to one on repeated starts. -/
theorem zero_visible_tv (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:weight B hB x<1) (u:V→ℝ) (hu:∀ y,0≤u y) (hu1:∑ y,u y=1)
    (hx:u x<1) :
    Tendsto (fun n:ℕ=>totalVariation (K:=Fin n)
       (row B hB (fun _=>x)) (prob u)) atTop (𝓝 1) := by
  have hret:=repeated_return_tends_one B hB x hw
  have hpow:=tendsto_pow_atTop_nhds_zero_of_lt_one (hu x) hx
  have hlo : Tendsto (fun n:ℕ=>row B hB (fun _:Fin n=>x) (fun _=>x)-u x^n) atTop (𝓝 1) := by
    simpa using hret.sub hpow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    have hb:=point_tv_row_bounds B hB (fun _:Fin n=>x) (fun _=>x) u hu hu1
    simpa [prob] using hb.1
  · intro n
    exact (point_tv_row_bounds B hB (fun _:Fin n=>x) (fun _=>x) u hu hu1).2

#print axioms row_tendsto
#print axioms row_nonneg
#print axioms strong_hermitian
#print axioms time_row_sum
#print axioms row_sum
#print axioms weight_cast
#print axioms weight_nonneg
#print axioms repeated_return_lower
#print axioms return_le_one
#print axioms repeated_return_tends_one
#print axioms q_row_square
#print axioms weight_le_one
#print axioms invisible_of_weight_one
#print axioms point_tv_bounds
#print axioms point_tv_row_bounds
#print axioms zero_visible_tv
end FractalRowLimit
