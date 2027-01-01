import FractalTypes
import FractalWindowKernel

noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate Matrix
namespace FractalTimeGrouping
open FractalTypes FractalCesaro FractalPurity FractalDensitySpectrum FractalWindowKernel
variable {V S L:Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  [Fintype L] [DecidableEq L]

/-- Strong-product spectral energies are a function of the letter histogram,
not the exponentially many individual spectral words. -/
theorem energy_histogram (e:V→ℝ) (n:ℕ) (w:Fin n→V):
    (∏ i,e (w i))=∏ v,e v^(histogram w v).val := by
  unfold histogram
  rw [←Finset.prod_fiberwise' univ w e]
  simp only [prod_const]

theorem distinct_product_energies_le (e:V→ℝ) (n:ℕ):
    (univ.image (fun w:Fin n→V=>∏ i,e (w i))).card ≤
      (n+1)^Fintype.card V := by
  let F : (V→Fin (n+1))→ℝ:=fun h=>∏ v,e v^(h v).val
  calc
    _≤(univ.image F).card:=by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨w,hw,he⟩:=Finset.mem_image.mp hq
      exact Finset.mem_image.mpr ⟨histogram w,mem_univ _,(energy_histogram e n w).symm.trans he⟩
    _≤Fintype.card (V→Fin (n+1)):=Finset.card_image_le
    _=_:=by simp [Fintype.card_pi]

/-- Arbitrary observation-clock Fourier kernel. -/
def kernel (e:L→ℝ) (F:ℝ→ℂ):Matrix L L ℂ :=
  fun k l=>F (e k-e l)

theorem groupMatrix_kernel (E:S→L) (a:S→ℂ) (e:L→ℝ) (F:ℝ→ℂ) :
    groupMatrix E a*kernel e F*(groupMatrix E a)ᴴ =
      fun i j=>a i*conj (a j)*F (e (E i)-e (E j)) := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (E j)]
  · simp only [Matrix.conjTranspose_apply,groupMatrix,if_pos rfl]
    rw [Matrix.mul_apply,Finset.sum_eq_single (E i)]
    · simp [groupMatrix,kernel]; ring
    · intro k hk hki
      simp [groupMatrix,Ne.symm hki]
    · simp
  · intro l hl hlj
    simp [Matrix.conjTranspose_apply,groupMatrix,Ne.symm hlj]
  · simp

theorem group_window_exact (E:S→L) (a:S→ℂ) (e:L→ℝ) (T:ℝ):
    windowDensity (e∘E) a T =
      groupMatrix E a*kernel e (fun g=>avg (phase g) T)*(groupMatrix E a)ᴴ := by
  rw [groupMatrix_kernel]
  ext i j
  exact windowDensity_entry (e∘E) a T i j

def hybridKernel (e:L→ℝ) (P Q:L→Prop) [DecidablePred P] [DecidablePred Q] :
    Matrix L L ℂ := fun k l=>if (P k∧P l)∨(Q k∧Q l∧e k=e l) then 1 else 0

theorem group_hybrid_exact (E:S→L) (a:S→ℂ) (e:L→ℝ) (P Q:L→Prop)
    [DecidablePred P] [DecidablePred Q] :
    hybridDensity (e∘E) a (P∘E) (Q∘E)=
      groupMatrix E a*hybridKernel e P Q*(groupMatrix E a)ᴴ := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (E j)]
  · simp only [Matrix.conjTranspose_apply,groupMatrix,if_pos rfl]
    rw [Matrix.mul_apply,Finset.sum_eq_single (E i)]
    · simp only [groupMatrix,hybridKernel,if_pos rfl,hybridDensity,Function.comp_apply]
      split_ifs <;> simp
    · intro k hk hki
      simp [groupMatrix,Ne.symm hki]
    · simp
  · intro l hl hlj
    simp [Matrix.conjTranspose_apply,groupMatrix,Ne.symm hlj]
  · simp

section Readout
variable {X:Type*} [Fintype X]

def sandwichDiag (B:Matrix X L ℂ) (F:Matrix L L ℂ) (x:X):ℂ :=
  (B*F*Bᴴ) x x

theorem sandwichDiag_sum (B:Matrix X L ℂ) (F:Matrix L L ℂ) (x:X):
    sandwichDiag B F x=∑ k,∑ l,B x k*conj (B x l)*F k l := by
  unfold sandwichDiag
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem column_cross_bound (B:Matrix X L ℂ) (p:L→ℝ)
    (hb:∀ k,∑ x,Complex.normSq (B x k)=p k) (k l:L):
    ∑ x,‖B x k‖*‖B x l‖≤Real.sqrt (p k)*Real.sqrt (p l) := by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq univ (fun x:X=>‖B x k‖) (fun x:X=>‖B x l‖)
  simp_rw [Complex.sq_norm,hb] at h
  have hp (k:L):0≤p k:=by rw [←hb]; exact sum_nonneg fun x _=>Complex.normSq_nonneg _
  have hn:0≤∑ x,‖B x k‖*‖B x l‖:=sum_nonneg fun x _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hh:(Real.sqrt (p k)*Real.sqrt (p l))^2=p k*p l := by
    rw [mul_pow,Real.sq_sqrt (hp k),Real.sq_sqrt (hp l)]
  exact le_of_sq_le_sq (by rw [hh]; exact h) (by positivity)

theorem abs_cross_sum (B:Matrix X L ℂ) (p:L→ℝ)
    (hb:∀ k,∑ x,Complex.normSq (B x k)=p k)
    (hs:∑ k,p k=1):
    (∑ k,∑ l,∑ x,‖B x k‖*‖B x l‖)≤Fintype.card L := by
  calc
    _≤∑ k,∑ l,Real.sqrt (p k)*Real.sqrt (p l):=
      sum_le_sum fun k _=>sum_le_sum fun l _=>column_cross_bound B p hb k l
    _=(∑ k,Real.sqrt (p k))^2:=by rw [pow_two,Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _≤_:=by
      have hh:=Finset.sum_mul_sq_le_sq_mul_sq univ (fun k:L=>Real.sqrt (p k)) (fun _=>1)
      have hp (k:L):0≤p k:=by rw [←hb]; exact sum_nonneg fun x _=>Complex.normSq_nonneg _
      simp_rw [mul_one,Real.sq_sqrt (hp _),hs,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_mul,mul_one] at hh
      exact hh

/-- An entrywise Fourier error of size ε is multiplied only by the
number of distinct energy groups, not the full spectral-word dimension. -/
theorem readout_error_grouped (B:Matrix X L ℂ) (F G:Matrix L L ℂ)
    (p:L→ℝ) (ε:ℝ) (hε:0≤ε) (hb:∀ k,∑ x,Complex.normSq (B x k)=p k)
    (hs:∑ k,p k=1) (hFG:∀ k l,‖F k l-G k l‖≤ε):
    ∑ x,‖sandwichDiag B F x-sandwichDiag B G x‖≤(Fintype.card L:ℝ)*ε := by
  have hpoint (x:X): ‖sandwichDiag B F x-sandwichDiag B G x‖≤
      ∑ k,∑ l,‖B x k‖*‖B x l‖*ε := by
    rw [sandwichDiag_sum,sandwichDiag_sum,←Finset.sum_sub_distrib]
    simp_rw [←Finset.sum_sub_distrib,←mul_sub]
    calc
      _≤∑ k,‖∑ l,B x k*conj (B x l)*(F k l-G k l)‖ := norm_sum_le _ _
      _≤_:=by
        apply sum_le_sum
        intro k hk
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro l hl
        rw [norm_mul,norm_mul,Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hFG k l) (by positivity)
  calc
    _≤∑ x,∑ k,∑ l,‖B x k‖*‖B x l‖*ε:=sum_le_sum fun x _=>hpoint x
    _=(∑ k,∑ l,∑ x,‖B x k‖*‖B x l‖)*ε:=by
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
    _≤_:=mul_le_mul_of_nonneg_right (abs_cross_sum B p hb hs) hε

end Readout

#print axioms sandwichDiag_sum
#print axioms column_cross_bound
#print axioms abs_cross_sum
#print axioms readout_error_grouped
#print axioms energy_histogram
#print axioms distinct_product_energies_le
#print axioms groupMatrix_kernel
#print axioms group_window_exact
#print axioms group_hybrid_exact
end FractalTimeGrouping
