import FractalPhaseAnalytic
import FractalPhaseRigidity
import FractalRowLimit

/-! Spectral rigidity after grouping coincident logarithmic frequencies.
The only remaining graph-specific input is a one-dimensional
nonzero-magnitude mode whose eigenvector has no zero coordinates. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace FractalGroupedOrbit
open FractalHaar FractalHaarPhysical FractalBridge FractalSpectral FractalPhysicalLimit
open FractalPhaseAnalytic FractalPhaseRigidity FractalCesaro FractalRowLimit
variable {V:Type*} [Fintype V] [DecidableEq V]

abbrev freq (lam:V→ℝ) := ↥(univ.image fun a=>Real.log (lam a))
def label (lam:V→ℝ) (a:V) : freq lam :=
  ⟨Real.log (lam a),mem_image_of_mem _ (mem_univ a)⟩

def groupCoeff (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ)
    (g:space lam) (x y:V) (r:freq lam) : ℂ :=
    ∑ a∈univ.filter (fun a=>label lam a=r),
      if lam a≠0 then baseCoeff U x y a*(g.2.1 a:ℂ) else 0

theorem grouped_orbit (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) (x y:V) (t:ℝ) :
    orbitAmp lam U g x y t=amplitude (fun r:freq lam=>(r:ℝ)) (groupCoeff lam U g x y) t := by
  classical
  unfold amplitude groupCoeff orbitAmp
  simp_rw [Finset.sum_mul]
  have hf : (∑ r:freq lam, ∑ a∈univ.filter (fun a=>label lam a=r),
      (if lam a≠0 then baseCoeff U x y a*(g.2.1 a:ℂ) else 0)*
         phase (Real.log (lam a)) t) =
      ∑ a,(if lam a≠0 then baseCoeff U x y a*(g.2.1 a:ℂ) else 0)*
         phase (Real.log (lam a)) t :=
    Finset.sum_fiberwise _ (label lam) _
  have he : (∑ a,if lam a≠0 then baseCoeff U x y a*
      (Complex.exp ((t:ℂ)*(Real.log (lam a):ℂ)*Complex.I)*(g.2.1 a:ℂ)) else 0) =
      ∑ a,(if lam a≠0 then baseCoeff U x y a*(g.2.1 a:ℂ) else 0)*
          phase (Real.log (lam a)) t := by
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hz:lam a=0
    · simp [hz]
    · rw [if_pos hz,if_pos hz,phase]
      ring_nf
  rw [he,←hf]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro a ha
  have hh : Real.log (lam a)=(r:ℝ) := congrArg Subtype.val (mem_filter.mp ha).2
  rw [hh]

theorem group_single (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) (x y a:V)
    (ha:lam a≠0) (hunique:∀ b,lam b≠0→label lam b=label lam a→b=a) :
    groupCoeff lam U g x y (label lam a)=baseCoeff U x y a*(g.2.1 a:ℂ) := by
  unfold groupCoeff
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro b hb hba
    by_cases hb0:lam b=0
    · simp [hb0]
    · exact False.elim (hba (hunique b hb0 (mem_filter.mp hb).2))
  · intro h; exact False.elim (h (by simp))

theorem group_readback (lam:V→ℝ) (U:(Matrix V V ℂ)ˣ) (g:space lam) (x a:V)
    (r:freq lam) :
    (∑ y,groupCoeff lam U g x y r*(U:Matrix V V ℂ) y a)=
      if label lam a=r ∧ lam a≠0 then (U:Matrix V V ℂ) x a*(g.2.1 a:ℂ) else 0 := by
  unfold groupCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (b:V) : (∑ y,(if lam b≠0 then baseCoeff U x y b*(g.2.1 b:ℂ) else 0)*
      (U:Matrix V V ℂ) y a)=
      if lam b≠0 then (U:Matrix V V ℂ) x b*(g.2.1 b:ℂ)*(if b=a then 1 else 0) else 0 := by
    by_cases hb:lam b=0
    · simp [hb]
    · rw [if_pos hb]
      simp_rw [if_pos hb,baseCoeff]
      have hh (y:V) : (U:Matrix V V ℂ) x b*(↑U⁻¹:Matrix V V ℂ) b y*(g.2.1 b:ℂ)*
          (U:Matrix V V ℂ) y a =
            ((U:Matrix V V ℂ) x b*(g.2.1 b:ℂ))*
            ((↑U⁻¹:Matrix V V ℂ) b y*(U:Matrix V V ℂ) y a) := by ring
      simp_rw [hh]
      rw [←Finset.mul_sum]
      rw [←Matrix.mul_apply,Units.inv_mul,Matrix.one_apply]
  simp_rw [h]
  by_cases ha:label lam a=r
  · rw [Finset.sum_eq_single a]
    · rw [if_pos rfl,mul_one]
      by_cases h0:lam a=0
      · rw [if_neg (not_not_intro h0),if_neg (fun h=>h.2 h0)]
      · rw [if_pos h0,if_pos ⟨ha,h0⟩]
    · intro b hb hba
      rw [if_neg hba,mul_zero]
      split_ifs <;> rfl
    · intro hm
      exact False.elim (hm (by simp [ha]))
  · rw [if_neg (show ¬(label lam a=r ∧ lam a≠0) from fun h=>ha h.1)]
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b≠a := by intro h; subst b; exact ha (mem_filter.mp hb).2
    rw [if_neg hba,mul_zero]
    split_ifs <;> rfl

theorem flat_orbit_witness (B:Matrix V V ℂ) (hB:B.IsHermitian) (x a:V)
    (ha:hB.eigenvalues a≠0)
    (hunique:∀ b,hB.eigenvalues b≠0→label hB.eigenvalues b=label hB.eigenvalues a→b=a)
    (hfull:∀ y,baseCoeff (specBasis B hB) x y a≠0)
    (hother:∃ b,b≠a ∧ hB.eigenvalues b≠0 ∧ (specBasis B hB:Matrix V V ℂ) x b≠0)
    (u:V→ℝ) (g:space hB.eigenvalues) :
    ∃ y t,positionLaw B hB x (magShift hB.eigenvalues t*g) y≠u y := by
  by_contra! h
  let lam:=hB.eigenvalues
  let U:=specBasis B hB
  have hclosed (y:V) (r:freq lam) (hr:r≠label lam a) : groupCoeff lam U g x y r=0 := by
    by_contra! hn
    have ha' : groupCoeff lam U g x y (label lam a)≠0 := by
      rw [group_single lam U g x y a ha hunique]
      exact mul_ne_zero (hfull y) (Circle.coe_ne_zero _)
    obtain ⟨t,ht⟩:=nonconstant_of_two (fun r:freq lam=>(r:ℝ))
      (groupCoeff lam U g x y) Subtype.val_injective r (label lam a) hn ha' hr (u y)
    have he:=h y t
    rw [positionLaw,orbitAmp_eq,grouped_orbit] at he
    exact ht he
  obtain ⟨b,hba,hb,hUb⟩:=hother
  have hl : label lam b≠label lam a := fun he=>hba (hunique b hb he)
  have hh:=group_readback lam U g x b (label lam b)
  simp_rw [hclosed _ _ hl,zero_mul,Finset.sum_const_zero] at hh
  have hb' : lam b≠0 := hb
  rw [if_pos ⟨True.intro,hb'⟩] at hh
  exact (mul_ne_zero hUb (Circle.coe_ne_zero _)) hh.symm

/-- A zero-invisible vertex in a nontrivial base cannot be supported on
only a single everywhere-visible eigencolumn. -/
theorem other_mode_of_invisible (B:Matrix V V ℂ) (hB:B.IsHermitian) (x a:V)
    (hx:invisible B hB x) (ha:hB.eigenvalues a≠0)
    (hfull:∀ y,baseCoeff (specBasis B hB) x y a≠0)
    (hne:∃ y,x≠y) :
    ∃ b,b≠a ∧ hB.eigenvalues b≠0 ∧ (specBasis B hB:Matrix V V ℂ) x b≠0 := by
  by_contra! h
  obtain ⟨y,hy⟩:=hne
  have hq:=hx y
  rw [if_neg hy] at hq
  unfold qEntry at hq
  rw [Finset.sum_eq_single a] at hq
  · rw [if_pos ha] at hq
    exact hfull y hq
  · intro b hb hba
    by_cases hz:hB.eigenvalues b=0
    · simp [hz]
    · rw [if_pos hz,baseCoeff,h b hba hz,zero_mul]
  · simp

/-- A one-dimensional full-support mode whose absolute eigenvalue occurs
only once provides a no-atom certificate for every zero-invisible row. -/
theorem primitive_mode_no_atom (B:Matrix V V ℂ) (hB:B.IsHermitian) (x a:V)
    (hx:invisible B hB x) (ha:hB.eigenvalues a≠0)
    (hunique:∀ b,hB.eigenvalues b≠0→label hB.eigenvalues b=label hB.eigenvalues a→b=a)
    (hfull:∀ y,baseCoeff (specBasis B hB) x y a≠0) (hne:∃ y,x≠y)
    (u:V→ℝ) :
    μ hB.eigenvalues {g|positionLaw B hB x g=u}=0 :=
  position_flat_null B hB x u (flat_orbit_witness B hB x a ha hunique hfull
     (other_mode_of_invisible B hB x a hx ha hfull hne) u)

theorem row_eq_mixture_of_invisible (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hx:invisible B hB x) {K:Type*} [Fintype K] (y:K→V) :
    row B hB (fun _=>x) y=FractalMixture.mixture (μ hB.eigenvalues) (positionLaw B hB x) y := by
  unfold row FractalMixture.mixture
  rw [zero_word_invisible B hB x hx,Complex.normSq_zero,zero_add]
  apply integral_congr_ae
  filter_upwards with g
  exact map_prod Complex.normSq _ _

set_option maxHeartbeats 1000000 in
/-- Complete asymptotic TV dichotomy for repeated starts in any Hermitian
base with an isolated absolute-eigenvalue mode of full support. Both
zero-visible and zero-invisible branches use actual physical rows. -/
theorem primitive_mode_repeated_tv (B:Matrix V V ℂ) (hB:B.IsHermitian) (x a:V)
    (ha:hB.eigenvalues a≠0)
    (hunique:∀ b,hB.eigenvalues b≠0→label hB.eigenvalues b=label hB.eigenvalues a→b=a)
    (hfull:∀ y,baseCoeff (specBasis B hB) x y a≠0) (hne:∃ y,x≠y)
    (u:V→ℝ) (hu:∀ y,0≤u y) (hu1:∑ y,u y=1) (hux:u x<1) :
    Tendsto (fun n:ℕ=>FractalMixtureLimit.totalVariation (K:=Fin (n+1))
       (row B hB (fun _=>x)) (FractalEmpirical.prob u)) atTop (𝓝 1) := by
  rcases lt_or_eq_of_le (weight_le_one B hB x) with hlt|heq
  · exact (zero_visible_tv B hB x hlt u hu hu1 hux).comp (tendsto_add_atTop_nat 1)
  · have hx:=invisible_of_weight_one B hB x heq
    have hnull:=primitive_mode_no_atom B hB x a hx ha hunique hfull hne u
    have hh (n:ℕ) : row B hB (fun _:Fin (n+1)=>x)=
        FractalMixture.mixture (μ hB.eigenvalues) (positionLaw B hB x) :=
      funext (row_eq_mixture_of_invisible B hB x hx)
    simp_rw [hh]
    exact actual_mixture_tv B hB x hx u hu hu1 hnull


#print axioms grouped_orbit
#print axioms group_single
#print axioms group_readback
#print axioms flat_orbit_witness
#print axioms other_mode_of_invisible
#print axioms primitive_mode_no_atom
#print axioms row_eq_mixture_of_invisible
#print axioms primitive_mode_repeated_tv
end FractalGroupedOrbit
