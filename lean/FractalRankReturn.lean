import FractalReturnRate

/-! T3: normalized visible spectral distribution, exact repeated return
as a collision probability, including the coherent zero sector. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalRankReturn
open FractalSpectral FractalHaar FractalHaarPhysical FractalBridge
open FractalPhysical FractalProduct FractalCollision FractalRowLimit FractalPhysicalLimit
variable {V:Type*} [Fintype V] [DecidableEq V]

def visibleMass (B:Matrix V V ℂ) (hB:B.IsHermitian) (x i:V) : ℝ :=
  if hB.eigenvalues i=0 then 0 else Complex.normSq ((specBasis B hB:Matrix V V ℂ) x i)

def visibleLaw (B:Matrix V V ℂ) (hB:B.IsHermitian) (x i:V) : ℝ :=
  visibleMass B hB x i / weight B hB x

theorem visibleMass_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (x i:V) :
    0≤visibleMass B hB x i := by
  unfold visibleMass; split_ifs
  · exact le_rfl
  · exact Complex.normSq_nonneg _

theorem diagonalCoeff_cast (B:Matrix V V ℂ) (hB:B.IsHermitian) (x i:V) :
    baseCoeff (specBasis B hB) x x i =
      (Complex.normSq ((specBasis B hB:Matrix V V ℂ) x i):ℂ) := by
  unfold baseCoeff
  rw [show (↑(specBasis B hB)⁻¹:Matrix V V ℂ) i x =
    conj ((specBasis B hB:Matrix V V ℂ) x i) from rfl]
  exact Complex.mul_conj _

theorem visibleMass_cast (B:Matrix V V ℂ) (hB:B.IsHermitian) (x i:V) :
    (visibleMass B hB x i:ℂ) =
      if hB.eigenvalues i≠0 then baseCoeff (specBasis B hB) x x i else 0 := by
  unfold visibleMass
  by_cases h:hB.eigenvalues i=0 <;> simp [h,diagonalCoeff_cast]

theorem visibleMass_sum (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) :
    ∑ i,visibleMass B hB x i=weight B hB x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,weight_cast]
  unfold qEntry
  exact Finset.sum_congr rfl fun i _=>visibleMass_cast B hB x i

theorem visibleLaw_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (x i:V) :
    0≤visibleLaw B hB x i := by
  exact div_nonneg (visibleMass_nonneg B hB x i) (weight_nonneg B hB x)

theorem visibleLaw_sum (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) : ∑ i,visibleLaw B hB x i=1 := by
  unfold visibleLaw
  rw [←Finset.sum_div,visibleMass_sum,div_self hw.ne']

def characteristic (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (g:space hB.eigenvalues) : ℂ :=
  ∑ a,(visibleLaw B hB x a:ℂ)*(g.2.1 a:ℂ)

theorem localReadout_characteristic (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (g:space hB.eigenvalues) (hw:0<weight B hB x) :
    localReadout hB.eigenvalues (specBasis B hB) g x x =
      (weight B hB x:ℂ)*characteristic B hB x g := by
  unfold localReadout characteristic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he : (weight B hB x:ℂ)*(visibleLaw B hB x a:ℂ)=
      (visibleMass B hB x a:ℂ) := by
    unfold visibleLaw
    rw [Complex.ofReal_div,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw.ne')]
  rw [←mul_assoc,he,visibleMass_cast]
  split_ifs <;> simp

def collisionProb (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (n:ℕ) : ℝ :=
  ∑ a:Fin n→V, ∑ b:Fin n→V,
    if energy hB.eigenvalues a=energy hB.eigenvalues b then
      (∏ i,visibleLaw B hB x (a i))*(∏ i,visibleLaw B hB x (b i)) else 0

def characteristicMoment (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (n:ℕ) : ℝ :=
  ∫ g, (Complex.normSq (characteristic B hB x g))^n ∂μ hB.eigenvalues

theorem repeated_return_characteristic (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) (n:ℕ) :
    row B hB (fun _:Fin n=>x) (fun _=>x) =
      (1-weight B hB x^n)^2 + weight B hB x^(2*n)*characteristicMoment B hB x n := by
  unfold row characteristicMoment
  simp only [ite_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←weight_cast B hB x,←Complex.ofReal_pow,←Complex.ofReal_one,
    ←Complex.ofReal_sub,Complex.normSq_ofReal]
  rw [←pow_two]
  congr 1
  have he (g:space hB.eigenvalues) :
      Complex.normSq (localReadout hB.eigenvalues (specBasis B hB) g x x ^ n) =
        weight B hB x^(2*n)*(Complex.normSq (characteristic B hB x g))^n := by
    rw [localReadout_characteristic B hB x g hw,map_pow,map_mul,Complex.normSq_ofReal,
        ←pow_two,mul_pow,←pow_mul]
  simp_rw [he]
  rw [integral_const_mul]

theorem visibleLaw_zero (B:Matrix V V ℂ) (hB:B.IsHermitian) (x i:V)
    (hz:hB.eigenvalues i=0) : visibleLaw B hB x i=0 := by
  simp [visibleLaw,visibleMass,hz]

theorem visibleWord_zero (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) {n:ℕ}
    (a:Fin n→V) (hz:energy hB.eigenvalues a=0) :
    (∏ i,visibleLaw B hB x (a i))=0 := by
  unfold energy at hz
  obtain ⟨i,hi,hzero⟩:=Finset.prod_eq_zero_iff.mp hz
  exact Finset.prod_eq_zero hi (visibleLaw_zero B hB x _ hzero)

/-- Characteristic function factorization for every word length. -/
theorem visible_character_power (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (n:ℕ) (g:space hB.eigenvalues) :
    charAmp (energy hB.eigenvalues)
      (fun a:Fin n→V=>((∏ i,visibleLaw B hB x (a i):ℝ):ℂ))
      (pairPhase hB.eigenvalues) g=(characteristic B hB x g)^n := by
  unfold characteristic charAmp
  rw [←show (∏ _:Fin n,∑ a,(visibleLaw B hB x a:ℂ)*(g.2.1 a:ℂ))=
      (∑ a,(visibleLaw B hB x a:ℂ)*(g.2.1 a:ℂ))^n by simp, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.prod_mul_distrib,←Complex.ofReal_prod]
  by_cases hz:energy hB.eigenvalues a=0
  · simp [hz,visibleWord_zero B hB x a hz]
  · rw [if_pos hz,wordChar_coe_prod hB.eigenvalues g a hz]

/-- Exact collision probability of two independent visible spectral words. -/
theorem collisionProb_characteristic (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (n:ℕ) :
    collisionProb B hB x n=characteristicMoment B hB x n := by
  let a:(Fin n→V)→ℂ := fun v=>((∏ i,visibleLaw B hB x (v i):ℝ):ℂ)
  have h:=collision_character_formula (μ hB.eigenvalues) (energy hB.eigenvalues) a
    (pairPhase hB.eigenvalues) (pairPhase_mul hB.eigenvalues)
    (pairPhase_norm hB.eigenvalues) (pairPhase_same hB.eigenvalues)
    (pairPhase_sep hB.eigenvalues) (pairPhase_integrable hB.eigenvalues)
  have hz:zeroAmp (energy hB.eigenvalues) a=0 := by
    unfold zeroAmp
    apply Finset.sum_eq_zero
    intro v hv
    by_cases he:energy hB.eigenvalues v=0
    · rw [if_pos he]
      change ((∏ i,visibleLaw B hB x (v i):ℝ):ℂ)=0
      rw [visibleWord_zero B hB x v he,Complex.ofReal_zero]
    · simp [he]
  have hc:collision (energy hB.eigenvalues) a=(collisionProb B hB x n:ℂ) := by
    unfold collision collisionProb
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases he:energy hB.eigenvalues v=energy hB.eigenvalues u <;>
      simp [he,a,Complex.ofReal_mul]
  rw [hc,hz,Complex.normSq_zero,Complex.ofReal_zero,zero_add] at h
  apply Complex.ofReal_injective
  rw [h]
  simp_rw [show a=(fun v:Fin n→V=>((∏ i,visibleLaw B hB x (v i):ℝ):ℂ)) from rfl,
    visible_character_power B hB x n, map_pow,characteristicMoment,integral_complex_ofReal]

theorem repeated_return_collision (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) (n:ℕ) :
    row B hB (fun _:Fin n=>x) (fun _=>x) =
      (1-weight B hB x^n)^2 + weight B hB x^(2*n)*collisionProb B hB x n := by
  rw [collisionProb_characteristic, repeated_return_characteristic B hB x hw]

#print axioms visibleLaw_zero
#print axioms visibleWord_zero
#print axioms visible_character_power
#print axioms collisionProb_characteristic
#print axioms repeated_return_collision

#print axioms visibleMass_nonneg
#print axioms diagonalCoeff_cast
#print axioms visibleMass_cast
#print axioms visibleMass_sum
#print axioms visibleLaw_nonneg
#print axioms visibleLaw_sum
#print axioms localReadout_characteristic
#print axioms repeated_return_characteristic
end FractalRankReturn
