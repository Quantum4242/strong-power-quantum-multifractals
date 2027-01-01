import FractalLocalLimit
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Construct a faithful signed exponential coordinate system directly from
the visible eigenvalues. The log span is taken over the integers. -/
noncomputable section
open FractalSignedLattice FractalLatticeMoment Finset Real Filter
open scoped Topology
namespace FractalFourierCube
variable {S : Type*} [Fintype S] {r : ℕ}

def decode (L : (Fin r → ℤ) →ₗ[ℤ] ℝ) : Multiplicative (Label r) →* ℝ where
  toFun u := signTwo u.toAdd.1 * exp (L u.toAdd.2)
  map_one' := by simp [signTwo]
  map_mul' u v := by simp [signTwo_add,exp_add]; ring

theorem decode_injective (L : (Fin r → ℤ) →ₗ[ℤ] ℝ) (hl : Function.Injective L) :
    Function.Injective (decode L) := by
  intro x y h
  change signTwo x.toAdd.1 * exp (L x.toAdd.2) = signTwo y.toAdd.1 * exp (L y.toAdd.2) at h
  have h1 := congrArg abs h
  simp only [abs_mul,signTwo_abs,one_mul,abs_of_pos (exp_pos _)] at h1
  apply Multiplicative.toAdd.injective
  refine Prod.ext (signTwo_injective ?_) (hl (exp_injective h1))
  rw [h1] at h
  exact mul_right_cancel₀ (exp_pos _).ne' h

def bit (x : ℝ) : ZMod 2 := if x < 0 then 1 else 0

lemma bit_exp (x : ℝ) (hx : x ≠ 0) : signTwo (bit x) * exp (log x) = x := by
  rw [←Real.log_abs,Real.exp_log (abs_pos.mpr hx)]
  rcases lt_or_gt_of_ne hx with h|h
  · simp [bit,signTwo,h,abs_of_neg h]
  · simp [bit,signTwo,not_lt.mpr h.le,abs_of_pos h]

/-- Faithful coordinates, with all projected integer vectors attained by
the group generated on support. No basis data are required from the caller. -/
theorem log_basis (p E : S → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0 → E i ≠ 0) :
    ∃ (r : ℕ) (a : S → Label r) (L : (Fin r → ℤ) →ₗ[ℤ] ℝ) (j : S),
      0 < p j ∧ a j = 0 ∧ Function.Injective L ∧ Full p a ∧
      ∀ i, p i ≠ 0 → E i = E j * decode L (Multiplicative.ofAdd (a i)) := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h
    have he (i : S) : p i = 0 := le_antisymm (h i) (hp i)
    simp [he] at hs
  have hj' := hn j hj.ne'
  let d : S → ℝ := fun i => if p i = 0 then 0 else log (E i / E j)
  let U := Submodule.span ℤ (Set.range d)
  let : Module.Finite ℤ U := Module.Finite.span_of_finite ℤ (Set.finite_range d)
  let m := Module.finrank ℤ U
  let b : U ≃ₗ[ℤ] (Fin m → ℤ) := (Module.finBasis ℤ U).equivFun
  let L := U.subtype.comp b.symm.toLinearMap
  have hl : Function.Injective L := U.subtype_injective.comp b.symm.injective
  let u : S → U := fun i => ⟨d i, Submodule.subset_span (Set.mem_range_self i)⟩
  let a : S → Label m := fun i => (bit (E i/E j), b (u i))
  have he (i : S) : L (a i).2 = d i := by
    change (b.symm (b (u i)) : U).val = d i
    rw [b.symm_apply_apply]
  have hz : a j = 0 := by
    apply Prod.ext
    · simp [a,bit,div_self hj']
    · apply hl
      rw [he]
      simp [d,div_self hj']
  refine ⟨m,a,L,j,hj,hz,hl,?_,?_⟩
  · intro z
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ (v:=d)).mp
      (show L z ∈ U from (b.symm z).property)
    let v : S → Label m := fun i => if p i = 0 then 0 else a i
    have hv (i : S) : v i ∈ ratios p a := by
      unfold v
      split
      · exact AddSubgroup.zero_mem _
      next hi =>
        exact AddSubgroup.subset_closure ⟨i,j,lt_of_le_of_ne (hp i) (Ne.symm hi),hj,by simp [hz]⟩
    have hv' (i : S) : L (v i).2 = d i := by
      by_cases h : p i = 0
      · simp [v,h,d]
      · simpa [v,h] using he i
    let w := ∑ i, c i • v i
    have hw : w ∈ ratios p a := AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _ (hv i) _)
    have hw' : w.2 = z := by
      apply hl
      simp only [w,Prod.snd_sum,map_sum]
      refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hc
      have hsnd : (c i • v i).2 = c i • (v i).2 :=
        map_zsmul (AddMonoidHom.snd (ZMod 2) (Fin m → ℤ)) (c i) (v i)
      rw [hsnd,map_zsmul,hv']
    exact ⟨w.1,by rw [← hw']; exact hw⟩
  · intro i hi
    change E i = E j * (signTwo (bit (E i / E j)) * exp (L (a i).2))
    rw [he,show d i = log (E i / E j) by simp [d,hi],bit_exp _ (div_ne_zero (hn i hi) hj')]
    field_simp

#print axioms decode_injective
#print axioms bit_exp
#print axioms log_basis
end FractalFourierCube
