import FractalMarginal

/-! A uniform subexponential return bound from a Haar neighbourhood of
identity, with visible-zero rows handled by their coherent return atom. -/
noncomputable section
open Finset Classical Filter MeasureTheory Set
open scoped BigOperators Topology Matrix ComplexConjugate ENNReal
namespace FractalReturnRate
open FractalHaar FractalHaarPhysical FractalBridge FractalSpectral FractalPhysicalLimit
open FractalRowLimit FractalMarginal
variable {V I:Type*} [Fintype V] [DecidableEq V] [Fintype I]

theorem positionLaw_continuous (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:V) :
    Continuous (fun g:space hB.eigenvalues=>positionLaw B hB x g y) := by
  unfold positionLaw localReadout
  apply Complex.continuous_normSq.comp
  apply continuous_finsetSum
  intro a ha
  by_cases hz:hB.eigenvalues a=0
  · simp [hz]; exact continuous_const
  · simp only [if_pos hz]
    exact continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)))

theorem position_return_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) :
    positionLaw B hB x 1 x=weight B hB x^2 := by
  have he:localReadout hB.eigenvalues (specBasis B hB) 1 x x=
      qEntry hB.eigenvalues (specBasis B hB) x x := by
    unfold localReadout qEntry
    apply Finset.sum_congr rfl
    intro a ha
    have h1 : (↑((1:space hB.eigenvalues).2.1 a):ℂ)=1 := rfl
    rw [h1,mul_one]
  rw [positionLaw,he,←weight_cast,Complex.normSq_ofReal,pow_two]

def returnNeighbourhood (B:Matrix V V ℂ) (hB:B.IsHermitian) (r:ℝ) : Set (space hB.eigenvalues) :=
  ⋂ x:V, if 0<weight B hB x then {g|r*weight B hB x^2<positionLaw B hB x g x} else univ

theorem returnNeighbourhood_open (B:Matrix V V ℂ) (hB:B.IsHermitian) (r:ℝ) :
    IsOpen (returnNeighbourhood B hB r) := by
  unfold returnNeighbourhood
  apply isOpen_iInter_of_finite
  intro x
  split_ifs
  · exact isOpen_lt continuous_const (positionLaw_continuous B hB x x)
  · exact isOpen_univ

theorem returnNeighbourhood_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (r:ℝ) (hr:r<1) :
    (1:space hB.eigenvalues)∈returnNeighbourhood B hB r := by
  unfold returnNeighbourhood
  apply mem_iInter.mpr
  intro x
  split_ifs with h
  · change r*weight B hB x^2<positionLaw B hB x 1 x
    rw [position_return_one]
    have hp:0<weight B hB x^2:=by positivity
    simpa using mul_lt_mul_of_pos_right hr hp
  · exact mem_univ _

theorem returnNeighbourhood_bound (B:Matrix V V ℂ) (hB:B.IsHermitian) (r:ℝ) (x:V)
    (g:space hB.eigenvalues) (hg:g∈returnNeighbourhood B hB r) :
    r*weight B hB x^2≤positionLaw B hB x g x := by
  rcases lt_or_eq_of_le (weight_nonneg B hB x) with h|h
  · have hh:=mem_iInter.mp hg x
    rw [if_pos h] at hh
    exact hh.le
  · rw [←h]
    simpa using positionLaw_nonneg B hB x g x

theorem returnNeighbourhood_pos (B:Matrix V V ℂ) (hB:B.IsHermitian) (r:ℝ) (hr:r<1) :
    0<(μ hB.eigenvalues).real (returnNeighbourhood B hB r) := by
  have hp:0<μ hB.eigenvalues (returnNeighbourhood B hB r) :=
    (returnNeighbourhood_open B hB r).measure_pos (μ hB.eigenvalues)
       ⟨1,returnNeighbourhood_one B hB r hr⟩
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

theorem exponential_local_lower (B:Matrix V V ℂ) (hB:B.IsHermitian) (r:ℝ) (hr:0<r)
    (x:I→V) (g:space hB.eigenvalues) (hg:g∈returnNeighbourhood B hB r) :
    r^Fintype.card I*wordWeight B hB x^2≤nonzeroProb B hB x x g := by
  unfold wordWeight nonzeroProb
  have hh:=Finset.prod_le_prod₀ (s:=univ) (f:=fun i:I=>r*weight B hB (x i)^2)
     (g:=fun i:I=>positionLaw B hB (x i) g (x i))
     (fun i _=>mul_nonneg hr.le (sq_nonneg _))
     (fun i _=>returnNeighbourhood_bound B hB r (x i) g hg)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow] at hh
  exact hh

theorem return_at_least_neighbourhood (B:Matrix V V ℂ) (hB:B.IsHermitian) (r:ℝ) (hr:0<r)
    (x:I→V) :
    (μ hB.eigenvalues).real (returnNeighbourhood B hB r) *
      (r^Fintype.card I * wordWeight B hB x^2)≤row B hB x x := by
  let E:=returnNeighbourhood B hB r
  let c:=r^Fintype.card I * wordWeight B hB x^2
  have hE:MeasurableSet E:=(returnNeighbourhood_open B hB r).measurableSet
  have hdom (g:space hB.eigenvalues) :
      E.indicator (fun _=>c) g≤nonzeroProb B hB x x g := by
    by_cases hg:g∈E
    · rw [Set.indicator_of_mem hg]; exact exponential_local_lower B hB r hr x g hg
    · rw [Set.indicator_of_notMem hg]; exact nonzeroProb_nonneg B hB x x g
  have ht:=integral_mono ((integrable_const c).indicator hE)
      (nonzeroProb_integrable B hB x x) hdom
  rw [integral_indicator_const c hE,smul_eq_mul] at ht
  rw [row_nonzero_form]
  exact ht.trans (le_add_of_nonneg_left (Complex.normSq_nonneg _))

/-- A common prefactor works for *every* initial word and every depth.
The exponential rate can be taken arbitrarily close to one. -/
theorem uniform_return_lower (B:Matrix V V ℂ) (hB:B.IsHermitian) (r:ℝ)
    (hr:0<r) (hr1:r<1) :
    ∃ C:ℝ,0<C ∧ ∀ (n:ℕ) (x:Fin n→V),C*r^n≤row B hB x x := by
  let C:ℝ:=(μ hB.eigenvalues).real (returnNeighbourhood B hB r)/4
  have hC:0<C:=div_pos (returnNeighbourhood_pos B hB r hr1) (by norm_num)
  have hC1:C≤1/4:=by
    unfold C
    have h: (μ hB.eigenvalues).real (returnNeighbourhood B hB r)≤1 := by
      have he:μ hB.eigenvalues (returnNeighbourhood B hB r)≤1 := by
        rw [←measure_univ (μ:=μ hB.eigenvalues)]
        exact measure_mono (subset_univ _)
      simpa [Measure.real] using ENNReal.toReal_mono (by norm_num: (1:ℝ≥0∞)≠⊤) he
    linarith
  refine ⟨C,hC,fun n x=>?_⟩
  by_cases h:wordWeight B hB x≤1/2
  · have hl:=return_lower_word B hB x
    have hrpow:r^n≤1:=pow_le_one₀ hr.le hr1.le
    have hsq:(1/4:ℝ)≤(1-wordWeight B hB x)^2:=by
      nlinarith [wordWeight_nonneg B hB x]
    exact (mul_le_of_le_one_right hC.le hrpow).trans (hC1.trans (hsq.trans hl))
  · have hl:=return_at_least_neighbourhood B hB r hr x
    simp only [Fintype.card_fin] at hl
    have hsq:(1/4:ℝ)≤wordWeight B hB x^2:=by
      nlinarith [lt_of_not_ge h,wordWeight_nonneg B hB x]
    have hfactor : 0≤(μ hB.eigenvalues).real (returnNeighbourhood B hB r)*r^n :=
      mul_nonneg (returnNeighbourhood_pos B hB r hr1).le (pow_nonneg hr.le _)
    have hb:=mul_le_mul_of_nonneg_right hsq hfactor
    unfold C
    linarith [show ((μ hB.eigenvalues).real (returnNeighbourhood B hB r)/4)*r^n =
      (1/4:ℝ)*((μ hB.eigenvalues).real (returnNeighbourhood B hB r)*r^n) by ring,
      show (μ hB.eigenvalues).real (returnNeighbourhood B hB r)*(r^n*wordWeight B hB x^2)=
       wordWeight B hB x^2*((μ hB.eigenvalues).real (returnNeighbourhood B hB r)*r^n) by ring]

#print axioms positionLaw_continuous
#print axioms position_return_one
#print axioms returnNeighbourhood_open
#print axioms returnNeighbourhood_one
#print axioms returnNeighbourhood_bound
#print axioms returnNeighbourhood_pos
#print axioms exponential_local_lower
#print axioms return_at_least_neighbourhood
#print axioms uniform_return_lower
end FractalReturnRate
