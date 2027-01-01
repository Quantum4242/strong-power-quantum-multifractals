import FractalPhysical
import FractalCollision

/-! Physically instantiated zero-sector splitting and shared-character
product identity, with no assumption of nondegeneracy or independent
factor phases. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalBridge
open FractalPhysical FractalCesaro FractalCollision FractalProduct
variable {K V:Type*} [Fintype K] [Fintype V] [DecidableEq V]

def baseCoeff (U:(Matrix V V ℂ)ˣ) (x y a:V) : ℂ :=
    (U:Matrix V V ℂ) x a * (↑U⁻¹:Matrix V V ℂ) a y

def qEntry (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (x y:V) : ℂ :=
    ∑ a, if lam a≠0 then baseCoeff U x y a else 0

theorem all_coeff_sum (U:(Matrix V V ℂ)ˣ) (x y:K→V) :
    (∑ a, ampCoeff U x y a) = if x=y then 1 else 0 := by
  unfold ampCoeff
  have hs := (Fintype.prod_sum (fun i v => (U:Matrix V V ℂ) (x i) v * (↑U⁻¹:Matrix V V ℂ) v (y i))).symm
  calc
    _ = ∏ i,∑ v:V,(U:Matrix V V ℂ) (x i) v*(↑U⁻¹:Matrix V V ℂ) v (y i) := hs
    _ = _ := ?_
  have h (i:K) : (∑ a:V,(U:Matrix V V ℂ) (x i) a*(↑U⁻¹:Matrix V V ℂ) a (y i)) =
      (1:Matrix V V ℂ) (x i) (y i) := by
    rw [←Matrix.mul_apply,Units.mul_inv]
  simp_rw [h]
  exact congrArg (fun M:Matrix (K→V) (K→V) ℂ => M x y) tensor_one

theorem nonzero_coeff_sum (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (x y:K→V) :
    (∑ a:K→V, if energy lam a≠0 then ampCoeff U x y a else 0) =
      ∏ i,qEntry lam U (x i) (y i) := by
  unfold qEntry
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz:energy lam a=0
  · rw [if_neg (not_not_intro hz)]
    obtain ⟨i,hi,hi0⟩ := Finset.prod_eq_zero_iff.mp hz
    exact (Finset.prod_eq_zero hi (by simp [hi0])).symm
  · rw [if_pos hz]
    have h (i:K) : lam (a i)≠0 := by
      intro hi
      exact hz (Finset.prod_eq_zero (mem_univ i) hi)
    simp [h,ampCoeff,baseCoeff]

/-- Zero product energy preserves exactly the initial delta minus the
tensor power of the nonzero spectral projector. -/
theorem actual_zeroAmp (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (x y:K→V) :
    zeroAmp (energy lam) (ampCoeff U x y) =
      (if x=y then 1 else 0) - ∏ i,qEntry lam U (x i) (y i) := by
  have h : zeroAmp (energy lam) (ampCoeff U x y) +
    (∑ a:K→V, if energy lam a≠0 then ampCoeff U x y a else 0) =
    ∑ a:K→V,ampCoeff U x y a := by
    unfold zeroAmp
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hz:energy lam a=0 <;> simp [hz]
  rw [nonzero_coeff_sum,all_coeff_sum] at h
  exact eq_sub_of_add_eq h

section Character
variable {G:Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable (μ:Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The weights define the actual local matrix readout; a shared character
is applied to every factor, and invisible zero eigenvalues are excluded. -/
def localAmp (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (χ:G→ℝ→ℂ) (g:G) (x y:V) : ℂ :=
    ∑ a, if lam a≠0 then baseCoeff U x y a * χ g (lam a) else 0

theorem product_charAmp (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (χ:G→ℝ→ℂ)
    (hm:∀ g (a:K→V),energy lam a≠0 →
      χ g (energy lam a)=∏ i,χ g (lam (a i)))
    (g:G) (x y:K→V) :
    charAmp (energy lam) (ampCoeff U x y)
      (fun g a => χ g (energy lam a)) g =
      ∏ i,localAmp lam U χ g (x i) (y i) := by
  unfold charAmp localAmp
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz:energy lam a=0
  · rw [if_neg (not_not_intro hz)]
    obtain ⟨i,hi,hi0⟩ := Finset.prod_eq_zero_iff.mp hz
    exact (Finset.prod_eq_zero hi (by simp [hi0])).symm
  · rw [if_pos hz]
    change ampCoeff U x y a * χ g (energy lam a) = _
    rw [hm g a hz]
    have h (i:K) : lam (a i)≠0 := by
      intro hi
      exact hz (Finset.prod_eq_zero (mem_univ i) hi)
    unfold ampCoeff
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_pos (h i)]
    rfl

/-- Integrated physical probability identity for a concrete invariant
separating character model. Its hypotheses explicitly isolate existence
of the chosen compact dual model (and zero-label extension). -/
theorem actual_character_cesaro (B:Matrix V V ℂ) (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ)
    (hB:B=(U:Matrix V V ℂ)*Matrix.diagonal (fun a => (lam a:ℂ))*(↑U⁻¹:Matrix V V ℂ))
    (χ:G→ℝ→ℂ)
    (hprod:∀ g (a:K→V),energy lam a≠0 → χ g (energy lam a)=∏ i,χ g (lam (a i)))
    (hm:∀ u v e,χ (u*v) e=χ u e*χ v e)
    (hn:∀ g e,‖χ g e‖=1)
    (hsep:∀ e f,e≠f → ∃ g,χ g e≠χ g f)
    (hint:∀ (a b:K→V), Integrable (fun g => χ g (energy lam a)*
      conj (χ g (energy lam b))) μ)
    (x y:K→V) :
    Tendsto (fun T:ℝ => avg (fun t => (Complex.normSq
      (CyclePilotMatrix.evolution (strongAdj B) t x y):ℂ)) T) atTop
      (𝓝 ((Complex.normSq ((if x=y then 1 else 0) -
        ∏ i,qEntry lam U (x i) (y i)):ℂ) +
        ∫ g,(Complex.normSq (∏ i,localAmp lam U χ g (x i) (y i)):ℂ) ∂μ)) := by
  have ht := actual_strong_cesaro B U lam hB x y
  have he : dephased lam U x y = collision (energy lam) (ampCoeff U x y) := rfl
  rw [he,collision_character_formula μ (energy lam) (ampCoeff U x y)
    (fun g a => χ g (energy lam a)) (fun u v a => hm u v _) (fun g a => hn g _)
    (fun i j hij g => congrArg (χ g) hij) (fun i j hij => hsep _ _ hij) hint,
    actual_zeroAmp] at ht
  simp_rw [product_charAmp lam U χ hprod] at ht
  exact ht

end Character

#print axioms all_coeff_sum
#print axioms nonzero_coeff_sum
#print axioms actual_zeroAmp
#print axioms product_charAmp
#print axioms actual_character_cesaro
end FractalBridge
