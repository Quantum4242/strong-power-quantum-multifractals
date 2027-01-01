import FractalNormalization
import FractalMixtureLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Transfer the certified physical Haar mixture into the exact
probabilistic TV theorem. Zero invisibility is expressed by the certified
nonzero spectral projector row; no flat prior atom is the remaining
spectral/nonuniformity hypothesis. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate
namespace FractalPhysicalLimit
open FractalHaar FractalHaarPhysical FractalSpectral FractalBridge FractalPhysical FractalProduct
open FractalCesaro FractalNormalization FractalMixture FractalMixtureLimit FractalEmpirical
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def positionLaw (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) :
    space hB.eigenvalues → V → ℝ :=
  fun g y=>Complex.normSq (localReadout hB.eigenvalues (specBasis B hB) g x y)

theorem positionLaw_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (g:space hB.eigenvalues) (y:V) : 0≤positionLaw B hB x g y :=
  Complex.normSq_nonneg _

theorem positionLaw_measurable (B:Matrix V V ℂ) (hB:B.IsHermitian) (x y:V) :
    Measurable (fun g:space hB.eigenvalues=>positionLaw B hB x g y) := by
  unfold positionLaw localReadout
  apply Continuous.measurable
  apply Complex.continuous_normSq.comp
  apply continuous_finsetSum
  intro a ha
  by_cases hz:hB.eigenvalues a=0
  · simp [hz]; exact continuous_const
  · simp only [if_pos hz]
    exact continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)))

def invisible (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) : Prop :=
   ∀ y,qEntry hB.eigenvalues (specBasis B hB) x y=if x=y then 1 else 0

theorem positionLaw_mass (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hx:invisible B hB x) (g:space hB.eigenvalues) :
    ∑ y,positionLaw B hB x g y=1 := by
  have h:=canonical_row_mass B hB g x
  rw [hx x,if_pos rfl] at h
  unfold positionLaw
  exact_mod_cast h

theorem zero_word_invisible (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hx:invisible B hB x) (y:K→V) :
    (if (fun _:K=>x)=y then (1:ℂ) else 0) -
     ∏ i,qEntry hB.eigenvalues (specBasis B hB) x (y i)=0 := by
  unfold invisible at hx
  simp_rw [hx]
  by_cases he:(fun _:K=>x)=y
  · subst y; simp
  · have hn:∃ i,x≠y i := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i,hi⟩ := hn
    have hh : (∏ i,if x=y i then (1:ℂ) else 0)=0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    simp [he,hh]

theorem invisible_actual_cesaro (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hx:invisible B hB x) (y:K→V) :
    Tendsto (fun T:ℝ => avg (fun t => (Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj B) t (fun _=>x) y):ℂ)) T) atTop
      (𝓝 (mixture (μ hB.eigenvalues) (positionLaw B hB x) y:ℂ)) := by
  have ht:=all_hermitian_haar B hB (fun _:K=>x) y
  have hz:=zero_word_invisible B hB x hx y
  have hp (g:space hB.eigenvalues) :
      Complex.normSq (∏ i,localReadout hB.eigenvalues (specBasis B hB) g x (y i)) =
      prob (positionLaw B hB x g) y := by
    unfold prob positionLaw
    exact map_prod Complex.normSq _ _
  simp only [hz,Complex.normSq_zero,Complex.ofReal_zero,zero_add] at ht
  simp_rw [hp,integral_complex_ofReal] at ht
  exact ht

/-- Actual long-time row versus a fixed target: all the analytic TV work
is now certified. For the full paper theorem the only remaining
nonuniformity premise in the zero-invisible repeated-start case is the
spectral proof that the flat-prior atom vanishes. -/
theorem actual_mixture_tv (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hx:invisible B hB x) (u:V→ℝ) (hu:∀ v,0≤u v) (hu1:∑ v,u v=1)
    (hflat:μ hB.eigenvalues {g|positionLaw B hB x g=u}=0) :
    Tendsto (fun n:ℕ=>totalVariation (K:=Fin (n+1))
      (mixture (μ hB.eigenvalues) (positionLaw B hB x)) (prob u)) atTop (𝓝 1) :=
  tv_tends_one (μ hB.eigenvalues) (positionLaw B hB x)
    (positionLaw_measurable B hB x) u (positionLaw_nonneg B hB x)
    (positionLaw_mass B hB x hx) hu hu1 hflat

#print axioms positionLaw_nonneg
#print axioms positionLaw_measurable
#print axioms positionLaw_mass
#print axioms zero_word_invisible
#print axioms invisible_actual_cesaro
#print axioms actual_mixture_tv
end FractalPhysicalLimit
