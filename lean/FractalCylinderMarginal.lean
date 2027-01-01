import FractalSwitchLocalTransfer
import FractalAllStarts

/-! Exact consistent prefix marginals on zero-free strong-power
Hilbert walks. This directly applies to the actual C4 Cesàro laws and
does not require explicit formulas for their latent phase density. -/
noncomputable section
open Classical Finset Filter MeasureTheory
open FractalHaar FractalHaarPhysical FractalBridge FractalSpectral
open FractalPhysicalLimit FractalMarginal FractalRowLimit FractalAllStarts
open FractalPhysical CyclePilotMatrix FractalC4Gap
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace FractalCylinder
variable {V I J K:Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] [Fintype K]

lemma nozero_product (lam:V→ℝ) (h:∀ j,lam j≠0) (u:K→V) :
    energy lam u≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>h (u i))

lemma nozero_projector (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hz:∀ j,hB.eigenvalues j≠0) (x y:V) :
    qEntry hB.eigenvalues (specBasis B hB) x y=if x=y then 1 else 0 := by
  let U:=specBasis B hB
  change (∑ a, if hB.eigenvalues a≠0 then (U:Matrix V V ℂ) x a*(↑U⁻¹:Matrix V V ℂ) a y else 0)=_
  calc
    _=∑ a,(U:Matrix V V ℂ) x a*(↑U⁻¹:Matrix V V ℂ) a y := by
      apply sum_congr rfl
      intro a _
      exact ite_eq_left (hz a)
    _=_ := by rw [←Matrix.mul_apply,Units.mul_inv,Matrix.one_apply]

lemma nozero_word_weight (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hz:∀ j,hB.eigenvalues j≠0) (x:K→V) :
    wordWeight B hB x=1 := by
  unfold wordWeight weight
  simp [nozero_projector B hB hz]

lemma nozero_row_mixture (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hz:∀ j,hB.eigenvalues j≠0) (x y:K→V) :
    row B hB x y=∫ g,nonzeroProb B hB x y g ∂μ hB.eigenvalues := by
  rw [row_nonzero_form]
  have h: (∏ i,qEntry hB.eigenvalues (specBasis B hB) (x i) (y i)) =
      if x=y then 1 else 0 := by
    rw [←nonzero_coeff_sum]
    calc
      _=∑ a:K→V,ampCoeff (specBasis B hB) x y a := by
        apply sum_congr rfl
        intro a _
        exact ite_eq_left (nozero_product _ hz a)
      _=_ := all_coeff_sum _ _ _
  rw [h,sub_self,Complex.normSq_zero,zero_add]

lemma nozero_marginal (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hz:∀ j,hB.eigenvalues j≠0) (x y:I→V) (z:J→V) :
    (∑ w:J→V,row B hB (Sum.elim x z) (Sum.elim y w)) = row B hB x y := by
  simp_rw [nozero_row_mixture B hB hz]
  rw [←integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [] with g
    simp_rw [nonzeroProb_split,←mul_sum,nonzeroProb_mass,nozero_word_weight B hB hz,mul_one]
  · intro w _
    exact nonzeroProb_integrable _ _ _ _

lemma base_det_nonzero (B:Matrix V V ℂ) (U:(Matrix V V ℂ)ˣ) (lam:V→ℝ)
    (hB:B=(U:Matrix V V ℂ)*Matrix.diagonal (fun a=>(lam a:ℂ))*(↑U⁻¹:Matrix V V ℂ))
    (hz:∀ a,lam a≠0) : B.det≠0 := by
  have hdet : ((U:Matrix V V ℂ).det) * ((↑U⁻¹:Matrix V V ℂ).det) = 1 := by
    rw [←Matrix.det_mul,Units.mul_inv,Matrix.det_one]
  have hu:=mul_ne_zero_iff.mp (show ((U:Matrix V V ℂ).det)*((↑U⁻¹:Matrix V V ℂ).det)≠0 by rw [hdet]; norm_num)
  rw [hB,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero hu.1 (prod_ne_zero_iff.mpr fun i _=>Complex.ofReal_ne_zero.mpr (hz i))) hu.2

lemma eigenvalues_nonzero (B:Matrix V V ℂ) (hB:B.IsHermitian) (hd:B.det≠0) (i:V) :
    hB.eigenvalues i≠0 := by
  rw [hB.det_eq_prod_eigenvalues] at hd
  exact Complex.ofReal_ne_zero.mp (prod_ne_zero_iff.mp hd i (mem_univ _))

lemma C4_eigenvalues_nonzero (i:Fin 4) : FractalSwitch.base_herm.eigenvalues i≠0 := by
  have h : ∀ j:Fin 4,c4Lam j≠0 := by intro j; fin_cases j <;> norm_num [c4Lam]
  exact eigenvalues_nonzero FractalSwitch.base FractalSwitch.base_herm
    (base_det_nonzero _ basis4 c4Lam FractalSwitch.square_basis h) i

theorem actual_C4_left_marginal (x y:I→Fin 4) (z:J→Fin 4) :
    (∑ w:J→Fin 4,FractalSwitch.P (Sum.elim x z) (Sum.elim y w))=FractalSwitch.P x y :=
  nozero_marginal _ _ C4_eigenvalues_nonzero x y z

theorem actual_C4_append_marginal {m n:ℕ} (x y:Fin m→Fin 4) (z:Fin n→Fin 4) :
    (∑ w:Fin n→Fin 4,FractalSwitch.P (Fin.append x z) (Fin.append y w))=FractalSwitch.P x y := by
  have h (w:Fin n→Fin 4) : FractalSwitch.P (Fin.append x z) (Fin.append y w)=
    FractalSwitch.P (Sum.elim x z) (Sum.elim y w) := by
    let e:Fin m⊕Fin n≃Fin (m+n):=finSumFinEquiv
    have h:=row_reindex FractalSwitch.base FractalSwitch.base_herm e (Fin.append x z) (Fin.append y w)
    have hx:Fin.append x z∘e=Sum.elim x z := by funext i; cases i <;> simp [e,Fin.append_left,Fin.append_right]
    have hy:Fin.append y w∘e=Sum.elim y w := by funext i; cases i <;> simp [e,Fin.append_left,Fin.append_right]
    rw [hx,hy] at h
    exact h.symm
  simp_rw [h]
  have h := actual_C4_left_marginal x y z
  have hinst : (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4)) =
      (@Pi.instFintype (Fin n) (fun _=>Fin 4) (instDecidableEqFin n) (Fin.fintype n) (fun _=>Fin.fintype 4)) := Subsingleton.elim _ _
  rw [hinst] at h
  exact h

#print axioms nozero_projector
#print axioms nozero_row_mixture
#print axioms nozero_marginal
#print axioms eigenvalues_nonzero
#print axioms C4_eigenvalues_nonzero
#print axioms actual_C4_left_marginal
#print axioms actual_C4_append_marginal
end FractalCylinder
