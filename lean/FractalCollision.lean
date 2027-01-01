import FractalCesaro
import Mathlib.MeasureTheory.Group.Integral

/-! Splitting the zero collision sector and actual character averages using
invariant probability measures. No numerical enumeration. -/
noncomputable section
open Finset Classical MeasureTheory
open scoped BigOperators ComplexConjugate
namespace FractalCollision
variable {S:Type*} [Fintype S]

def collision (E:S→ℝ) (a:S→ℂ) : ℂ :=
  ∑ i, ∑ j, if E i=E j then a i * conj (a j) else 0

def zeroAmp (E:S→ℝ) (a:S→ℂ) : ℂ := ∑ i, if E i=0 then a i else 0
def nonzeroCollision (E:S→ℝ) (a:S→ℂ) : ℂ :=
  ∑ i, ∑ j, if E i≠0 ∧ E i=E j then a i * conj (a j) else 0

theorem collision_zero_split (E:S→ℝ) (a:S→ℂ) :
    collision E a = (Complex.normSq (zeroAmp E a):ℂ) + nonzeroCollision E a := by
  rw [←Complex.mul_conj]
  unfold collision zeroAmp nonzeroCollision
  rw [map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz:E i=0 <;> by_cases hw:E j=0 <;>
    by_cases he:E i=E j <;> simp_all [eq_comm]

section Character
variable {G:Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable (μ:Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The averaging character orthogonality follows from invariance itself,
not from assumed cancellation of the integral. -/
theorem char_average (χ:G→ℂ) (hm:∀ u v,χ (u*v)=χ u*χ v)
    (hsep:∃ u,χ u≠1) : (∫ g,χ g ∂μ)=0 := by
  obtain ⟨u,hu⟩ := hsep
  have h := integral_mul_left_eq_self (μ:=μ) χ u
  simp_rw [hm,integral_const_mul] at h
  have he : (χ u-1)*(∫ g,χ g ∂μ)=0 := by rw [sub_mul,one_mul,h,sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hu)

/-- A separating family of unit-modulus characters over the nonzero
energies; the compact dual's invariant probability is a special case.
Explicit assumptions isolate Haar existence and point separation from
the algebraic statement. -/
theorem character_pair_average (E:S→ℝ) (χ:G→S→ℂ)
    (hm:∀ u v i,χ (u*v) i=χ u i*χ v i)
    (hn:∀ u i,‖χ u i‖=1)
    (hsame:∀ i j,E i=E j → ∀ g,χ g i=χ g j)
    (hsep:∀ i j,E i≠E j → ∃ g,χ g i≠χ g j)
    (i j:S) :
    (∫ g,χ g i*conj (χ g j) ∂μ) = if E i=E j then 1 else 0 := by
  by_cases h:E i=E j
  · rw [if_pos h]
    have he : ∀ g,χ g i*conj (χ g j)=1 := by
      intro g
      rw [hsame i j h g,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
      norm_num
    simp_rw [he]
    simp
  · rw [if_neg h]
    apply char_average μ
    · intro u v
      simp only [hm,map_mul]
      ring
    · obtain ⟨g,hg⟩ := hsep i j h
      refine ⟨g,?_⟩
      intro he
      have hu : χ g j*conj (χ g j)=1 := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
        norm_num
      apply hg
      calc
        χ g i = χ g i*(conj (χ g j)*χ g j) := by rw [mul_comm (conj (χ g j)),hu,mul_one]
        _ = χ g j := by rw [←mul_assoc,he,one_mul]

def charAmp (E:S→ℝ) (a:S→ℂ) (χ:G→S→ℂ) (g:G) : ℂ :=
  ∑ i, if E i≠0 then a i*χ g i else 0

theorem charAmp_sq (E:S→ℝ) (a:S→ℂ) (χ:G→S→ℂ) (g:G) :
    (Complex.normSq (charAmp E a χ g):ℂ) =
      ∑ i, ∑ j, if E i≠0 ∧ E j≠0 then
        (a i*conj (a j))*(χ g i*conj (χ g j)) else 0 := by
  unfold charAmp
  rw [←Complex.mul_conj,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz:E i=0 <;> by_cases hw:E j=0 <;>
    simp [hz,hw,map_mul] <;> ring

/-- Full finite-dimensional multiplicative spectral dephasing identity
once the separating invariant character model is supplied. Includes the
coherent zero energy term. -/
theorem collision_character_formula (E:S→ℝ) (a:S→ℂ) (χ:G→S→ℂ)
    (hm:∀ u v i,χ (u*v) i=χ u i*χ v i)
    (hn:∀ u i,‖χ u i‖=1)
    (hsame:∀ i j,E i=E j → ∀ g,χ g i=χ g j)
    (hsep:∀ i j,E i≠E j → ∃ g,χ g i≠χ g j)
    (hint:∀ i j, Integrable (fun g => χ g i*conj (χ g j)) μ) :
    collision E a = (Complex.normSq (zeroAmp E a):ℂ) +
      ∫ g,(Complex.normSq (charAmp E a χ g):ℂ) ∂μ := by
  rw [collision_zero_split]
  congr 1
  simp_rw [charAmp_sq]
  have hi (i j:S) : Integrable (fun g => if E i≠0 ∧ E j≠0 then
       (a i*conj (a j))*(χ g i*conj (χ g j)) else 0) μ := by
    by_cases hz:E i≠0 ∧ E j≠0
    · simpa [hz] using (hint i j).const_mul (a i*conj (a j))
    · simp [hz]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  unfold nonzeroCollision
  apply Finset.sum_congr rfl
  intro i hi'
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz:E i=0 <;> by_cases hw:E j=0 <;>
    by_cases he:E i=E j <;> simp_all [integral_const_mul,character_pair_average μ E χ hm hn hsame hsep]

end Character

#print axioms collision_zero_split
#print axioms char_average
#print axioms character_pair_average
#print axioms charAmp_sq
#print axioms collision_character_formula
end FractalCollision
