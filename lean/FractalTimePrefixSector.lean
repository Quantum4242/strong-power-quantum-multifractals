import FractalTimePrefixTrace

/-! The suffix trace of an energy-selected sector is an iid spectral
average of the corresponding prefix energy-sector law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalProduct FractalEmpirical FractalTimeCLT FractalDensitySpectrum FractalWindowKernel
variable {V:Type*} [Fintype V] [DecidableEq V]

def mulEnergyLabel (E:V→ℝ) {m n:ℕ} (e:Fin m⊕Fin n≃Fin (m+n))
    (z:Fin n→V) (l:↥(energyLabels E m)) : ↥(energyLabels E (m+n)) :=
  ⟨l.val*(∏ i,E (z i)),by
    obtain ⟨w,hw,he⟩:=mem_image.mp l.property
    exact mem_image.mpr ⟨splitWordEquiv e (w,z),mem_univ _,by rw [product_split_word,he]⟩⟩

lemma mulEnergyLabel_injective (E:V→ℝ) {m n:ℕ} (e:Fin m⊕Fin n≃Fin (m+n))
    (z:Fin n→V) (hz:(∏ i,E (z i))≠0) :
    Function.Injective (mulEnergyLabel E e z) := by
  intro l l' hl
  apply Subtype.ext
  exact mul_right_cancel₀ hz (congrArg Subtype.val hl)

lemma mulEnergyLabel_word (E:V→ℝ) {m n:ℕ} (e:Fin m⊕Fin n≃Fin (m+n))
    (z:Fin n→V) (w:Fin m→V) :
    energyLabelOf E (m+n) (splitWordEquiv e (w,z))=
      mulEnergyLabel E e z (energyLabelOf E m w) := by
  apply Subtype.ext
  exact product_split_word e E w z

lemma prefix_selected_stratum (U:Matrix V V ℂ) (x:V) (E:V→ℝ) {m n:ℕ}
    (e:Fin m⊕Fin n≃Fin (m+n)) (z:Fin n→V)
    (hz:(∏ i,E (z i))≠0) (a:Fin m→V)
    (P:↥(energyLabels E (m+n))→Prop):
    dephasedWord U x (fun w:Fin m→V => fun l:↥(energyLabels E (m+n))=>
      P l ∧ (∏ i,E (splitWordEquiv e (w,z) i))=l.val) a =
      sectorProb U x E m (P ∘ mulEnergyLabel E e z) a := by
  let f:=mulEnergyLabel E e z
  have hi := mulEnergyLabel_injective E e z hz
  let F:↥(energyLabels E (m+n))→ℝ := fun l=>
    Complex.normSq (coherentWord U x (fun w:Fin m→V=>P l ∧
      (∏ i,E (splitWordEquiv e (w,z) i))=l.val) a)
  have hsum : ∑ l, F l = ∑ l:↥(energyLabels E m),F (f l) := by
    rw [←sum_image hi.injOn]
    symm
    apply sum_subset (subset_univ _)
    intro l _ hl
    have hn (w:Fin m→V) : ¬(∏ i,E (splitWordEquiv e (w,z) i))=l.val := by
      intro h
      apply hl
      refine mem_image.mpr ⟨energyLabelOf E m w,mem_univ _,?_⟩
      rw [←mulEnergyLabel_word E e z w]
      exact Subtype.ext h
    simp [F,coherentWord,hn]
  unfold dephasedWord
  change ∑ l,F l = _
  rw [hsum]
  unfold sectorProb
  apply sum_congr rfl
  intro l _
  unfold F
  have he (w:Fin m→V) :
      (∏ i,E (splitWordEquiv e (w,z) i))=(f l).val ↔ (∏ i,E (w i))=l.val := by
    rw [product_split_word]
    exact mul_left_inj' hz
  simp_rw [he]
  have hpf : (P ∘ mulEnergyLabel E e z) l=P (f l) := rfl
  rw [hpf]
  by_cases hp:P (f l)
  · simp only [hp,true_and,if_true,wordGroup_entry]
  · simp [hp,coherentWord]

theorem selected_suffix_trace (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ)
    (hE:∀ i,E i≠0) {m n:ℕ} (e:Fin m⊕Fin n≃Fin (m+n)) (a:Fin m→V)
    (P:↥(energyLabels E (m+n))→Prop):
    (∑ y:Fin n→V,sectorProb U x E (m+n) P (splitWordEquiv e (a,y))) =
      ∑ z:Fin n→V,prob (fun i=>Complex.normSq (U x i)) z *
        sectorProb U x E m (P ∘ mulEnergyLabel E e z) a := by
  have h := dephasedWord_suffix_trace (K:=Fin (m+n)) (J:=Fin m) (R:=Fin n)
    (L:=↥(energyLabels E (m+n))) U hU x
    (fun w l=>P l ∧ (∏ i,E (w i))=l.val) e a
  have hf1 : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ =
    (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  try rw [hf1] at h
  simp_rw [prefix_selected_stratum U x E e _ (prod_ne_zero_iff.mpr (fun i _=>hE _)) a P] at h
  convert h using 1
  unfold sectorProb
  simp_rw [wordGroup_dephase]

#print axioms prefix_selected_stratum
#print axioms selected_suffix_trace
end FractalTimeGrouping
