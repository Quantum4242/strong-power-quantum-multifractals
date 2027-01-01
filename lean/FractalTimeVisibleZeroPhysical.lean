import FractalTimeVisibleZero
noncomputable section
set_option maxHeartbeats 300000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalProduct FractalDensitySpectrum FractalCesaro FractalIIDMoments FractalWindowKernel
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem sourceWaveMatrix_apply (W:Matrix S S ℂ) (x y i:S):
    sourceWaveMatrix W x y i=W y i*conj (W x i) := by
  unfold sourceWaveMatrix
  rw [Matrix.mul_apply,sum_eq_single i]
  · simp [groupMatrix]
  · intro j hj hne
    simp [groupMatrix,hne]
  · simp

open FractalPhysical FractalSpectral FractalRankReturn FractalPhaseRigidity in
theorem zeroWordProb_physical (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (c:ℝ) (n:ℕ) (t:ℝ) (y:Fin n→V):
    zeroWordProb (specBasis B hB) x hB.eigenvalues c n t y=
      Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B) (c*t) y (fun _=>x)) := by
  unfold zeroWordProb wave
  simp_rw [sourceWaveMatrix_apply]
  have hp:=physical_amp (K:=Fin n) B (specBasis B hB) hB.eigenvalues (spec_decomposition B hB) (c*t) y (fun _=>x)
  have hclass : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  rw [hclass] at hp
  rw [hp]
  have hcoeff (w:Fin n→V):
      ampCoeff (specBasis B hB) y (fun _=>x) w=
        tensor (specBasis B hB:Matrix V V ℂ) y w*conj (tensor (specBasis B hB:Matrix V V ℂ) (fun _=>x) w):=by
    unfold ampCoeff tensor
    simp only [prod_mul_distrib,map_prod]
    congr 1
  simp only [amplitude,hcoeff,FractalPhysical.energy,scaled_phase,←mul_assoc,←sum_mul,←Complex.sq_norm]
  rw [norm_mul,phase_norm,mul_one]

#print axioms sourceWaveMatrix_apply
#print axioms zeroWordProb_physical

open FractalPhysical FractalSpectral in
theorem specBasis_two_sided (B:Matrix V V ℂ) (hB:B.IsHermitian):
    ((specBasis B hB:Matrix V V ℂ)ᴴ*(specBasis B hB:Matrix V V ℂ)=1) ∧
    ((specBasis B hB:Matrix V V ℂ)*(specBasis B hB:Matrix V V ℂ)ᴴ=1) := by
  exact ⟨Units.inv_mul (specBasis B hB),Units.mul_inv (specBasis B hB)⟩

open FractalPhysical FractalSpectral in
theorem physical_visible_zero_bound (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (c:ℝ) (hc:0<c) (n:ℕ) (t:ℝ):
    (∑ y:Fin n→V,|Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B) (c*t) y (fun _=>x))-
      initialDelta x n y|)≤4*Real.sqrt ((1-zeroWeight (specBasis B hB) x hB.eigenvalues)^n) := by
  let U:Matrix V V ℂ:=specBasis B hB
  have hu:=specBasis_two_sided B hB
  have hU:Uᴴ*U=1:=hu.1
  have hr:U*Uᴴ=1:=hu.2
  have h:=zeroWord_uniform_bound U hU hr x hB.eigenvalues c hc n t
  apply h.trans' _
  apply le_of_eq
  apply sum_congr rfl
  intro y hy
  rw [zeroWordProb_physical]

open FractalPhysical FractalSpectral in
theorem physical_zeroLaw_l1_limit (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (h0:0<zeroWeight (specBasis B hB) x hB.eigenvalues) (c:ℕ→ℝ) (hc:∀ n,0<c n)
    (ν:ℕ→Measure ℝ) [∀ n,IsProbabilityMeasure (ν n)]:
    Tendsto (fun n=>∑ y:Fin n→V,|(∫ t,Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B) (c n*t) y (fun _=>x)) ∂ν n)
      -initialDelta x n y|) atTop (𝓝 0) := by
  let U:Matrix V V ℂ:=specBasis B hB
  have hu:=specBasis_two_sided B hB
  have hU:Uᴴ*U=1:=hu.1
  have hr:U*Uᴴ=1:=hu.2
  have ht:=zeroLaw_l1_limit U hU hr x hB.eigenvalues h0 c hc ν
  apply ht.congr
  intro n
  apply sum_congr rfl
  intro y hy
  unfold zeroLawProb
  congr 2
  apply integral_congr_ae
  exact Eventually.of_forall (fun t=>zeroWordProb_physical B hB x (c n) n t y)

open FractalPhysical FractalSpectral FractalEntropyFinite in
theorem physical_zeroLaw_entropy_rate (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (h0:0<zeroWeight (specBasis B hB) x hB.eigenvalues) (c:ℕ→ℝ) (hc:∀ n,0<c n)
    (ν:ℕ→Measure ℝ) [∀ n,IsProbabilityMeasure (ν n)]:
    Tendsto (fun n=>entropy (fun y:Fin n→V=>∫ t,
      Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=Fin n) B) (c n*t) y (fun _=>x)) ∂ν n)/(n:ℝ)) atTop (𝓝 0) := by
  let U:Matrix V V ℂ:=specBasis B hB
  have hu:=specBasis_two_sided B hB
  have hU:Uᴴ*U=1:=hu.1
  have hr:U*Uᴴ=1:=hu.2
  have ht:=zeroLaw_entropy_rate U hU hr x hB.eigenvalues h0 c hc ν
  apply ht.congr
  intro n
  congr 2
  funext y
  unfold zeroLawProb
  congr 1
  funext t
  exact zeroWordProb_physical B hB x (c n) n t y

#print axioms specBasis_two_sided
#print axioms physical_visible_zero_bound
#print axioms physical_zeroLaw_l1_limit
#print axioms physical_zeroLaw_entropy_rate
end FractalTimeGrouping

