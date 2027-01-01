import FractalDensityMarginals
import FractalIIDMoments

noncomputable section
open FractalDensitySpectrum FractalDensityMarginals FractalEntropyFinite
open FractalIIDMoments FractalPhysical Finset
namespace FractalCut
variable {S T : Type*} [Fintype S] [Fintype T]

theorem group_reindex [DecidableEq S] [DecidableEq T]
    (e : S ≃ T) (E : S → ℝ) (F : T → ℝ) (a : S → ℂ) (b : T → ℂ)
    (he : ∀ x, E x = F (e x)) (ha : ∀ x, a x = b (e x)) :
    entropy (groupMass (label E) a) = entropy (groupMass (label F) b) := by
  have h : univ.image E = univ.image F := by
    rw [show E = F ∘ e by exact funext he,←image_image]
    have hh : univ.image e = univ := by
      ext t; simp
    rw [hh]
  let l : Levels E ≃ Levels F := {
    toFun := fun k => ⟨k.1,h ▸ k.2⟩
    invFun := fun k => ⟨k.1,h.symm ▸ k.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← entropy_reindex l]
  congr 1
  funext k
  simp only [groupMass,Function.comp_apply]
  rw [←e.sum_comp (fun i => if label F i = l k then Complex.normSq (b i) else 0)]
  apply sum_congr rfl
  intro i _
  have hh : label E i = k ↔ label F (e i) = l k := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change E i = k.val ↔ F (e i) = k.val
    rw [he]
  simp only [hh,ha]

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cut_reindex (E : V → ℝ) (b : V → ℂ) (m n : ℕ) :
    entropy (groupMass (label (productEnergy (energy (K:=Fin m) E) (energy (K:=Fin n) E)))
      (productAmp (wordAmp b) (wordAmp b))) =
    entropy (groupMass (label (energy (K:=Fin (m+n)) E)) (wordAmp b)) := by
  apply group_reindex (Fin.appendEquiv m n)
  · intro u
    change _ = ∏ i, E (Fin.append u.1 u.2 i)
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    rfl
  · intro u
    change _ = ∏ i, b (Fin.append u.1 u.2 i)
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    rfl

omit [DecidableEq V] in
theorem word_zero {K : Type*} [Fintype K] [DecidableEq K] (E : V → ℝ) (b : V → ℂ)
    (hn : ∀ i, Complex.normSq (b i) ≠ 0 → E i ≠ 0) :
    zeroWeight (energy (K:=K) E) (wordAmp b) = 0 := by
  apply sum_eq_zero
  intro u _
  split
  next h =>
    by_contra hp
    refine (show energy E u ≠ 0 from ?_) h
    apply prod_ne_zero_iff.mpr
    intro i hi
    apply hn
    intro hz
    apply hp
    rw [Complex.normSq_eq_zero]
    exact Finset.prod_eq_zero hi (Complex.normSq_eq_zero.mp hz)
  · rfl

#print axioms group_reindex
#print axioms cut_reindex
#print axioms word_zero
end FractalCut
