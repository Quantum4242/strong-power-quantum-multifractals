import FractalTimeGroupedSpatialTV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments FractalProduct FractalDensitySpectrum FractalWindowKernel
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem criticalGroupedWindow_entry (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (g:ℝ→ℝ) (n:ℕ) (y:Fin n→V):
    criticalGroupedWindow U x E c s g n y=
      (tensor (K:=Fin n) U *
      (show Matrix (Fin n→V) (Fin n→V) ℂ from fun i j=>wordAmp (fun k=>conj (U x k)) i*conj (wordAmp (fun k=>conj (U x k)) j)*
        weightedKernel g (criticalClock (fun k=>Complex.normSq (U x k)) E c s n*
          (c n*(∏ k,E (i k))-c n*(∏ k,E (j k))))) *(tensor (K:=Fin n) U)ᴴ) y y := by
  unfold criticalGroupedWindow wordGroup sandwichDiag
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  have h:=groupMatrix_kernel (energyLabelOf E n) (wordAmp (fun k=>conj (U x k)))
    (fun l=>c n*l.val) (fun z=>weightedKernel g (criticalClock (fun k=>Complex.normSq (U x k)) E c s n*z))
  simp only [Matrix.mul_assoc] at h
  rw [←Matrix.mul_assoc (groupMatrix (energyLabelOf E n) (wordAmp (fun k=>conj (U x k)))) _ _,←Matrix.mul_assoc _ _ (tensor (K:=Fin n) U)ᴴ]
  simp only [Matrix.mul_assoc,h,energyLabelOf]
#print axioms criticalGroupedWindow_entry

theorem criticalGroupedHybrid_entry (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℕ→ℝ) (s:ℝ)
    (g:ℝ→ℝ) (n:ℕ) (hc:0<c n) (y:Fin n→V):
    criticalGroupedHybrid U x E c s g n y=
      (tensor (K:=Fin n) U *
      (weightedKernel g 0 • hybridDensity (fun w:Fin n→V=>c n*(∏ i,E (w i)))
        (wordAmp (fun k=>conj (U x k)))
        (fun w=>criticalClock (fun k=>Complex.normSq (U x k)) E c s n*|c n*(∏ i,E (w i))|≤Real.exp (-(Real.sqrt (Real.sqrt n))))
        (fun w=>Real.exp (Real.sqrt (Real.sqrt n))≤criticalClock (fun k=>Complex.normSq (U x k)) E c s n*|c n*(∏ i,E (w i))|))
      *(tensor (K:=Fin n) U)ᴴ) y y := by
  unfold criticalGroupedHybrid wordGroup sandwichDiag
  let G:=groupMatrix (energyLabelOf E n) (wordAmp (fun k=>conj (U x k)))
  let P:=slowLabel (fun i=>Complex.normSq (U x i)) E c s n
  let Q:=fastLabel (fun i=>Complex.normSq (U x i)) E c s n
  let e:↥(energyLabels E n)→ℝ:=fun l=>c n*l.val
  have hK:weightedHybridKernel e P Q g=weightedKernel g 0 • hybridKernel e P Q:=by
    ext k l
    by_cases h:(P k∧P l)∨(Q k∧Q l∧e k=e l) <;> simp [weightedHybridKernel,hybridKernel,h]
  change ((tensor (K:=Fin n) U*G)*weightedHybridKernel e P Q g*(tensor (K:=Fin n) U*G)ᴴ) y y=_
  rw [hK,Matrix.conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hP:P∘energyLabelOf E n=(fun w:Fin n→V=>criticalClock (fun k=>Complex.normSq (U x k)) E c s n*|c n*(∏ i,E (w i))|≤Real.exp (-(Real.sqrt (Real.sqrt n)))):=by
    funext w
    apply propext
    simp [P,slowLabel,energyLabelOf,Function.comp_apply,abs_mul,abs_of_pos hc,mul_assoc]
  have hQ:Q∘energyLabelOf E n=(fun w:Fin n→V=>Real.exp (Real.sqrt (Real.sqrt n))≤criticalClock (fun k=>Complex.normSq (U x k)) E c s n*|c n*(∏ i,E (w i))|):=by
    funext w
    apply propext
    simp [Q,fastLabel,energyLabelOf,Function.comp_apply,abs_mul,abs_of_pos hc,mul_assoc]
  have h:=group_hybrid_exact (energyLabelOf E n) (wordAmp (fun k=>conj (U x k))) e P Q
  have hEq: hybridDensity (fun w:Fin n→V=>c n*(∏ i,E (w i)))
        (wordAmp (fun k=>conj (U x k)))
        (fun w=>criticalClock (fun k=>Complex.normSq (U x k)) E c s n*|c n*(∏ i,E (w i))|≤Real.exp (-(Real.sqrt (Real.sqrt n))))
        (fun w=>Real.exp (Real.sqrt (Real.sqrt n))≤criticalClock (fun k=>Complex.normSq (U x k)) E c s n*|c n*(∏ i,E (w i))|)=
    hybridDensity (e∘energyLabelOf E n) (wordAmp (fun k=>conj (U x k))) (P∘energyLabelOf E n) (Q∘energyLabelOf E n):=by
    ext i j
    simp [hybridDensity,Function.comp_apply,e,P,Q,slowLabel,fastLabel,energyLabelOf,abs_mul,abs_of_pos hc,mul_assoc]
  rw [hEq,h]
  unfold G
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
#print axioms criticalGroupedHybrid_entry

theorem dephasedPosition_entry (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (n:ℕ) (y:Fin n→V):
    (dephasedPosition U x E n y:ℂ)=
      (tensor (K:=Fin n) U *
        dephaseDensity (fun w:Fin n→V=>∏ i,E (w i)) (wordAmp (fun k=>conj (U x k))) *
        (tensor (K:=Fin n) U)ᴴ) y y := by
  unfold dephasedPosition sectorProb
  simp only [if_true,Complex.ofReal_sum,←Complex.mul_conj]
  have h: (wordGroup U x E n*(wordGroup U x E n)ᴴ) y y=
      ∑ l,wordGroup U x E n y l*conj (wordGroup U x E n y l):=by
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply]
  rw [←h]
  unfold wordGroup
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (groupMatrix (energyLabelOf E n) (wordAmp (fun k=>conj (U x k)))) _ _,
      ←Matrix.mul_assoc _ _ (tensor (K:=Fin n) U)ᴴ,groupDensity]
  have hEq:dephaseDensity (energyLabelOf E n) (wordAmp (fun k=>conj (U x k)))=
      dephaseDensity (fun w:Fin n→V=>∏ i,E (w i)) (wordAmp (fun k=>conj (U x k))):=by
    ext i j
    simp [dephaseDensity,energyLabelOf,Subtype.ext_iff]
  rw [hEq]
  simp only [Matrix.mul_assoc]
#print axioms dephasedPosition_entry
end FractalTimeGrouping
