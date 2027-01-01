import FractalTimeCriticalSpatialTV
import FractalArithmeticWeightedStability
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel
variable {V:Type*} [Fintype V] [DecidableEq V]

def energyLabelOf (E:V→ℝ) (n:ℕ) (w:Fin n→V):↥(energyLabels E n):=
  ⟨∏ i,E (w i),mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩

def wordGroup (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ):Matrix (Fin n→V) ↥(energyLabels E n) ℂ :=
  tensor (K:=Fin n) U * groupMatrix (energyLabelOf E n) (wordAmp (fun i=>conj (U x i)))

theorem wordGroup_entry (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ) (y:Fin n→V) (l:↥(energyLabels E n)):
    wordGroup U x E n y l=coherentWord U x (fun w=>(∏ i,E (w i))=l.val) y := by
  unfold wordGroup coherentWord
  rw [Matrix.mul_apply]
  have hu : @Finset.univ (Fin n→V) (@Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _) = (Finset.univ :Finset (Fin n→V)):=congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [hu]
  apply sum_congr rfl
  intro w hw
  unfold groupMatrix energyLabelOf tensor wordAmp
  by_cases h:(∏ i,E (w i))=l.val
  · have hh: (⟨∏ i,E (w i),mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩:↥(energyLabels E n))=l:=Subtype.ext h
    simp [hh,h,prod_mul_distrib]
  · have hh: (⟨∏ i,E (w i),mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩:↥(energyLabels E n))≠l:=fun hh=>h (congrArg Subtype.val hh)
    simp [hh,h]

theorem wordGroup_mask (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ)
    (P:↥(energyLabels E n)→Prop) (y:Fin n→V):
    wave (wordGroup U x E n) (fun l=>if P l then 1 else 0) y=
      coherentWord U x (fun w=>P (energyLabelOf E n w)) y := by
  unfold wave wordGroup coherentWord
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  rw [sum_comm]
  have hu : @Finset.univ (Fin n→V) (@Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _) = (Finset.univ :Finset (Fin n→V)):=congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [hu]
  apply sum_congr rfl
  intro w hw
  rw [sum_eq_single (energyLabelOf E n w)]
  · unfold groupMatrix tensor wordAmp
    by_cases h:P (energyLabelOf E n w) <;> simp [h,prod_mul_distrib]
  · intro l hl hne
    simp [groupMatrix,Ne.symm hne]
  · simp

theorem wordGroup_dephase (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ)
    (P:↥(energyLabels E n)→Prop) (y:Fin n→V):
    (∑ l:↥(energyLabels E n),if P l then Complex.normSq (wordGroup U x E n y l) else 0)=
      dephasedWord U x (fun w l=>P l ∧ (∏ i,E (w i))=l.val) y := by
  unfold dephasedWord
  apply sum_congr rfl
  intro l hl
  by_cases h:P l
  · simp [h,wordGroup_entry]
  · simp [h,coherentWord]

#print axioms wordGroup_entry
#print axioms wordGroup_mask
#print axioms wordGroup_dephase

def slowLabel (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ) (l:↥(energyLabels E n)):Prop :=
  criticalClock p E c s n*c n*|l.val|≤Real.exp (-(Real.sqrt (Real.sqrt n)))

def fastLabel (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ) (l:↥(energyLabels E n)):Prop :=
  Real.exp (Real.sqrt (Real.sqrt n))≤criticalClock p E c s n*c n*|l.val|

def sectorProb (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ)
    (P:↥(energyLabels E n)→Prop) (y:Fin n→V):ℝ :=
  ∑ l:↥(energyLabels E n),if P l then Complex.normSq (wordGroup U x E n y l) else 0

theorem sectorProb_mass (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (n:ℕ)
    (P:↥(energyLabels E n)→Prop):
    ∑ y:Fin n→V,sectorProb U x E n P y=
      ∑ w:Fin n→V,if P (energyLabelOf E n w) then prob (fun i=>Complex.normSq (U x i)) w else 0 := by
  unfold sectorProb
  simp_rw [wordGroup_dephase]
  have h:=dephasedWord_mass U hU x (fun w:Fin n→V=>P (energyLabelOf E n w))
    (fun w l=>P l ∧ (∏ i,E (w i))=l.val)
    (fun w l h=>by
      have hh:energyLabelOf E n w=l:=Subtype.ext h.2
      simpa [hh] using h.1)
    (fun w h=>⟨energyLabelOf E n w,h,rfl⟩)
    (fun w l l' h h'=>Subtype.ext (h.2.symm.trans h'.2))
  have h' := coherentWord_mass U hU x (fun w:Fin n→V=>P (energyLabelOf E n w))
  have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hf] at h h'
  exact h.trans h'

theorem label_sector_split (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ)
    (P Q:↥(energyLabels E n)→Prop) (hdisj:∀ l,¬(P l∧Q l)) (y:Fin n→V):
    sectorProb U x E n (fun _=>True) y=
      sectorProb U x E n P y+sectorProb U x E n Q y+
      sectorProb U x E n (fun l=>¬P l∧¬Q l) y := by
  unfold sectorProb
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  by_cases hP:P l <;> by_cases hQ:Q l <;> simp_all

theorem critical_shell_sector_zero (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (hc:∀ n,0<c n) (he:∀ i,U x i≠0→E i≠0):
    Tendsto (fun n=>∑ y:Fin n→V,sectorProb U x E n
      (fun l=>¬slowLabel (fun i=>Complex.normSq (U x i)) E c s n l ∧ ¬fastLabel (fun i=>Complex.normSq (U x i)) E c s n l) y)
      atTop (𝓝 0) := by
  let p:V→ℝ:=fun i=>Complex.normSq (U x i)
  have h:=critical_shell_mass p E (fun _=>Complex.normSq_nonneg _) hu hv
    (fun i hi=>he i (fun h=>hi (by simp [p,h]))) c hc s
  apply h.congr
  intro n
  rw [sectorProb_mass U hU x E n]
  simp [slowLabel,fastLabel,energyLabelOf,not_le,p]

#print axioms sectorProb_mass
#print axioms label_sector_split
#print axioms critical_shell_sector_zero

def hybridPosition (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ) (y:Fin n→V):ℝ :=
  hybridProb (wordGroup U x E n) (slowLabel (fun i=>Complex.normSq (U x i)) E c s n)
    (fastLabel (fun i=>Complex.normSq (U x i)) E c s n) y

def dephasedPosition (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ) (y:Fin n→V):ℝ :=
  sectorProb U x E n (fun _=>True) y

theorem slow_fast_disjoint (p E:V→ℝ) (c:ℕ→ℝ) (s:ℝ) (n:ℕ) (hn:0<n) (l:↥(energyLabels E n)):
    ¬(slowLabel p E c s n l∧fastLabel p E c s n l):=by
  intro h
  have hpos:0<Real.sqrt (Real.sqrt (n:ℝ)):=Real.sqrt_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have hlt:Real.exp (-(Real.sqrt (Real.sqrt (n:ℝ))))<Real.exp (Real.sqrt (Real.sqrt (n:ℝ))):=Real.exp_lt_exp.mpr (by linarith)
  exact (not_le_of_gt hlt) (h.2.trans h.1)

theorem critical_hybrid_dephased_tv (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (hc:∀ n,0<c n) (he:∀ i,U x i≠0→E i≠0):
    Tendsto (fun n=>(∑ y:Fin n→V,|hybridPosition U x E c s n y-dephasedPosition U x E n y|)/2)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  let p:V→ℝ:=fun i=>Complex.normSq (U x i)
  let fast:(n:ℕ)→(Fin n→V)→ℝ:=fun n=>sectorProb U x E n (fastLabel p E c s n)
  let b:(n:ℕ)→(Fin n→V)→ℝ:=fun n y=>dephasedWord U x (criticalSector p E c s n) y+fast n y
  have hh:=critical_spatial_hybrid_tv U hU x E c s hu hv hc he fast
  have hhy (n:ℕ) (y:Fin n→V):hybridPosition U x E c s n y=
    Complex.normSq (coherentWord U x (criticalCut p E c s n) y)+fast n y := by
    unfold hybridPosition hybridProb fast sectorProb
    rw [wordGroup_mask]
    rfl
  have hh':Tendsto (fun n=>(∑ y:Fin n→V,|hybridPosition U x E c s n y-b n y|)/2) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
    simp_rw [hhy,b]
    exact hh
  have hshell:=critical_shell_sector_zero U hU x E c s hu hv hc he
  have herr:Tendsto (fun n=>∑ y:Fin n→V,|b n y-dephasedPosition U x E n y|) atTop (𝓝 0) := by
    apply hshell.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply sum_congr rfl
    intro y hy
    have hs:=label_sector_split U x E n (slowLabel p E c s n) (fastLabel p E c s n)
      (slow_fast_disjoint p E c s n hn) y
    have hl:sectorProb U x E n (slowLabel p E c s n) y=dephasedWord U x (criticalSector p E c s n) y:=by
      unfold sectorProb
      rw [wordGroup_dephase]
      unfold criticalSector slowLabel criticalCut
      congr 1
      funext w l
      apply propext
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨by simpa [h₂] using h₁,h₂⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨by simpa [h₂] using h₁,h₂⟩
    unfold dephasedPosition b fast
    rw [hs,hl]
    have hnon:0≤sectorProb U x E n (fun l=>¬slowLabel p E c s n l∧¬fastLabel p E c s n l) y:=by
      unfold sectorProb
      exact sum_nonneg fun l _=>by split_ifs <;> simp [Complex.normSq_nonneg]
    rw [show dephasedWord U x (criticalSector p E c s n) y+
      sectorProb U x E n (fastLabel p E c s n) y-
      (dephasedWord U x (criticalSector p E c s n) y+sectorProb U x E n (fastLabel p E c s n) y+
      sectorProb U x E n (fun l=>¬slowLabel p E c s n l∧¬fastLabel p E c s n l) y)=
      -sectorProb U x E n (fun l=>¬slowLabel p E c s n l∧¬fastLabel p E c s n l) y by ring,
      abs_neg,abs_of_nonneg hnon]
  exact tv_error_transfer (hybridPosition U x E c s) (hybridPosition U x E c s) b (dephasedPosition U x E) _ (by simp) herr hh'

#print axioms slow_fast_disjoint
#print axioms critical_hybrid_dephased_tv

def criticalGroupedWindow (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (g:ℝ→ℝ) (n:ℕ) (y:Fin n→V):ℂ:=
  sandwichDiag (wordGroup U x E n)
    (kernel (fun l=>c n*l.val) (fun z=>weightedKernel g
      (criticalClock (fun i=>Complex.normSq (U x i)) E c s n*z))) y

def criticalGroupedHybrid (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (g:ℝ→ℝ) (n:ℕ) (y:Fin n→V):ℂ:=
  sandwichDiag (wordGroup U x E n)
    (weightedHybridKernel (fun l=>c n*l.val) (slowLabel (fun i=>Complex.normSq (U x i)) E c s n)
      (fastLabel (fun i=>Complex.normSq (U x i)) E c s n) g) y

theorem criticalGroupedHybrid_eq (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hc:∀ n,0<c n) (g:ℝ→ℝ) (hg:∫ t,g t=1) (n:ℕ) (hn:0<n) (y:Fin n→V):
    criticalGroupedHybrid U x E c s g n y=(hybridPosition U x E c s n y:ℂ) := by
  unfold criticalGroupedHybrid
  have hi:Function.Injective (fun l:↥(energyLabels E n)=>c n*l.val):=fun l m h=>Subtype.ext (mul_left_cancel₀ (hc n).ne' h)
  rw [hybridProb_readout _ _ hi _ _ (slow_fast_disjoint _ _ _ _ _ hn) g y,hg]
  simp [hybridPosition]

theorem critical_grouped_window_spatial_tv (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    (hc:∀ n,0<c n) (he:∀ i,U x i≠0→E i≠0)
    (g:ℝ→ℝ) (hg:∫ t,g t=1)
    (herr:Tendsto (fun n=>∑ y:Fin n→V,‖criticalGroupedWindow U x E c s g n y-
      criticalGroupedHybrid U x E c s g n y‖) atTop (𝓝 0)):
    Tendsto (fun n=>(∑ y:Fin n→V,|(criticalGroupedWindow U x E c s g n y).re-dephasedPosition U x E n y|)/2)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  have hhy:=critical_hybrid_dephased_tv U hU x E c s hu hv hc he
  have herror:Tendsto (fun n=>∑ y:Fin n→V,|(criticalGroupedWindow U x E c s g n y).re-hybridPosition U x E c s n y|) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ herr
    · exact Eventually.of_forall fun n=>sum_nonneg fun y _=>abs_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply sum_le_sum
      intro y hy
      rw [criticalGroupedHybrid_eq U x E c s hc g hg n hn y]
      simpa using Complex.abs_re_le_norm (criticalGroupedWindow U x E c s g n y-(hybridPosition U x E c s n y:ℂ))
  exact tv_error_transfer (fun n y=>(criticalGroupedWindow U x E c s g n y).re)
    (hybridPosition U x E c s) (dephasedPosition U x E) (dephasedPosition U x E) _
    herror (by simp) hhy

#print axioms criticalGroupedHybrid_eq
#print axioms critical_grouped_window_spatial_tv
end FractalTimeGrouping
