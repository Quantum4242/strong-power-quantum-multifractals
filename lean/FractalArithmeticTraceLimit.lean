import FractalArithmeticTraceNorm
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate Matrix
namespace FractalArithmetic
open FractalTimeGrouping FractalFiniteInfo FractalFiniteInfoEntropy FractalCesaro FractalWindowKernel FractalTimeCLT FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem hybridDensity_hermitian {S:Type*} [Fintype S] [DecidableEq S]
    (E:S→ℝ) (a:S→ℂ) (P Q:S→Prop) [DecidablePred P] [DecidablePred Q]:
    (hybridDensity E a P Q).IsHermitian := by
  ext i j
  unfold hybridDensity
  rw [Matrix.conjTranspose_apply,Complex.star_def]
  have hh : ((P j∧P i)∨(Q j∧Q i∧E j=E i)) ↔ ((P i∧P j)∨(Q i∧Q j∧E i=E j)) := by
    rw [eq_comm (a:=E j)]; tauto
  by_cases h:(P i∧P j)∨(Q i∧Q j∧E i=E j)
  · simp [h,hh.mpr h,mul_comm]
  · simp [h,not_iff_not.mpr hh |>.mpr h]

def hybridErrorMatrix {S:Type*} [Fintype S] [DecidableEq S]
    (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T u v:ℝ):Matrix S S ℂ :=
  timedDensity ν E a T-hybridDensity E a (fun k=>T*|E k|≤u) (fun k=>v≤T*|E k|)

theorem hybridErrorMatrix_hermitian {S:Type*} [Fintype S] [DecidableEq S]
    (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T u v:ℝ):
    (hybridErrorMatrix ν E a T u v).IsHermitian :=
  (timedDensity_hermitian ν E a T).sub (hybridDensity_hermitian _ _ _ _)

/-- Conventional half trace-norm distance, defined also for possibly
subnormalized hybrid objects. This controls every isometric readout. -/
def hybridTraceDistance {S:Type*} [Fintype S] [DecidableEq S]
    (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T u v:ℝ):ℝ :=
  (1/2)*hermitianTraceNorm (hybridErrorMatrix ν E a T u v) (hybridErrorMatrix_hermitian ν E a T u v)

theorem hybridTraceDistance_readout_lower {S:Type*} [Fintype S] [DecidableEq S]
    (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T u v:ℝ)
    (U:Matrix S S ℂ) (hU:Uᴴ*U=1):
    (1/2)*(∑ x,‖(U*timedDensity ν E a T*Uᴴ) x x-
      (U*hybridDensity E a (fun k=>T*|E k|≤u) (fun k=>v≤T*|E k|)*Uᴴ) x x‖)≤
      hybridTraceDistance ν E a T u v := by
  unfold hybridTraceDistance
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := traceNorm_diagonal_le (hybridErrorMatrix ν E a T u v) (hybridErrorMatrix_hermitian ν E a T u v) U hU
  simpa only [hybridErrorMatrix,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply] using h

/-- A stronger T5 conclusion than position-only total variation:
the density error vanishes in trace distance, uniformly controlling
all orthonormal basis measurements. Invisible zero letters are allowed. -/
theorem visible_realAlg_ac_trace_limit {d:ℕ} (hd:0<d) (e:Fin d→ℝ) (he:∀ i,IsIntegral ℚ (e i))
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hE:∀ i,b i≠0→e i≠0)
    (hvar:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |e j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume):
    let p := fun i=>Complex.normSq (b i)
    let T := criticalClock p e c s
    let r := fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
    Tendsto (fun n=>hybridTraceDistance ν (fun w:Fin n→Fin d=>c n*(∏ i,e (w i)))
      (wordAmp b) (T n) (Real.exp (-r n)) (Real.exp (r n))) atTop (𝓝 0) := by
  let p:=fun i=>Complex.normSq (b i)
  let T:=criticalClock p e c s
  let r:=fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
  let E := fun n (w:Fin n→Fin d)=>c n*(∏ i,e (w i))
  let A := fun n=>hybridErrorMatrix ν (E n) (wordAmp b) (T n) (Real.exp (-r n)) (Real.exp (r n))
  have hA (n:ℕ):(A n).IsHermitian:=hybridErrorMatrix_hermitian ν (E n) (wordAmp b) (T n) (Real.exp (-r n)) (Real.exp (r n))
  let U := fun n=>diagonalizingReadout (A n) (hA n)
  have hU (n:ℕ):(U n)ᴴ*U n=1:=diagonalizingReadout_isometry (A n) (hA n)
  have h:=visible_realAlg_ac_physical_limit hd e he b hb hE hvar c hc s U hU ν hac
  have h':=h.const_mul (1/2:ℝ)
  simp only [mul_zero] at h'
  apply h'.congr'
  filter_upwards [] with n
  change (1/2)*_ = hybridTraceDistance ν (E n) (wordAmp b) (T n) (Real.exp (-r n)) (Real.exp (r n))
  unfold hybridTraceDistance
  change (1/2)*_ = (1/2)*hermitianTraceNorm (A n) (hA n)
  rw [traceNorm_diagonalizing (A n) (hA n)]
  change (1/2)*_=(1/2)*(∑ x,‖(U n*A n*(U n)ᴴ) x x‖)
  unfold A hybridErrorMatrix
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]
  rfl

#print axioms hybridDensity_hermitian
#print axioms hybridTraceDistance_readout_lower
#print axioms visible_realAlg_ac_trace_limit
end FractalArithmetic
