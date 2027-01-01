import FractalArithmeticTraceBounds
import FractalFiniteInfoEntropyDensityBounds
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate Matrix ComplexOrder
namespace FractalArithmetic
open FractalTimeGrouping FractalFiniteInfoEntropy FractalDensitySpectrum FractalWindowKernel FractalTimeCLT FractalEmpirical FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {S:Type*} [Fintype S] [DecidableEq S]

theorem traceNorm_sub_le (A B:Matrix S S ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian):
    hermitianTraceNorm (A-B) (hA.sub hB)≤hermitianTraceNorm A hA+hermitianTraceNorm B hB := by
  let U:=diagonalizingReadout (A-B) (hA.sub hB)
  have hU:=diagonalizingReadout_isometry (A-B) (hA.sub hB)
  rw [traceNorm_diagonalizing (A-B) (hA.sub hB)]
  change (∑ x,‖(U*(A-B)*Uᴴ) x x‖)≤_
  rw [Matrix.mul_sub,Matrix.sub_mul]
  calc
    _≤∑ x,(‖(U*A*Uᴴ) x x‖+‖(U*B*Uᴴ) x x‖):=sum_le_sum fun x _=>norm_sub_le _ _
    _≤_:=by rw [sum_add_distrib]; exact add_le_add (traceNorm_diagonal_le A hA U hU) (traceNorm_diagonal_le B hB U hU)

theorem traceNorm_psd (A:Matrix S S ℂ) (hA:A.PosSemidef):
    hermitianTraceNorm A hA.isHermitian=A.trace.re := by
  unfold hermitianTraceNorm
  simp_rw [abs_of_nonneg (hA.eigenvalues_nonneg _)]
  have h:=congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  simpa [Complex.re_sum] using h.symm

theorem traceNorm_psd_sub_le (A B:Matrix S S ℂ) (hA:A.PosSemidef) (hB:B.PosSemidef):
    hermitianTraceNorm (A-B) (hA.isHermitian.sub hB.isHermitian)≤A.trace.re+B.trace.re := by
  have h:=traceNorm_sub_le A B hA.isHermitian hB.isHermitian
  rw [traceNorm_psd A hA,traceNorm_psd B hB] at h
  exact h

def maskedAmplitude (a:S→ℂ) (P:S→Prop) [DecidablePred P] : S→ℂ :=
  fun k=>if P k then a k else 0

/-- Dephasing in a real energy alphabet requires only finite labels, not
a Fintype on the real numbers. -/
theorem real_dephase_psd (E:S→ℝ) (a:S→ℂ):(dephaseDensity E a).PosSemidef := by
  let E':S→↥(univ.image E):=fun i=>⟨E i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have h : dephaseDensity E a=dephaseDensity E' a:=by
    ext i j
    simp [dephaseDensity,E',Subtype.mk.injEq]
  rw [h]
  rw [←groupDensity]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem dephase_trace_mass {L:Type*} [DecidableEq L] (E:S→L) (a:S→ℂ):
    (dephaseDensity E a).trace.re=∑ i,Complex.normSq (a i) := by
  simp [Matrix.trace,Matrix.diag,dephaseDensity,Complex.mul_conj,Complex.re_sum]

theorem hybrid_dephase_split (E:S→ℝ) (a:S→ℂ) (T u v:ℝ)
    (hd:∀ k,¬(T*|E k|≤u∧v≤T*|E k|)):
    hybridDensity E a (fun k=>T*|E k|≤u) (fun k=>v≤T*|E k|)-dephaseDensity E a =
      dephaseDensity (fun _:S=>()) (maskedAmplitude a (fun k=>T*|E k|≤u))-
      dephaseDensity E (maskedAmplitude a (fun k=>¬v≤T*|E k|)) := by
  ext i j
  simp only [Matrix.sub_apply,hybridDensity,dephaseDensity,maskedAmplitude]
  by_cases hE:E i=E j
  · simp only [hE,eq_self, and_true]
    have hh:=hd j
    by_cases hi:T*|E j|≤u
    · have hq:¬v≤T*|E j|:=fun h=>hh ⟨hi,h⟩
      simp [hi,hq]
    · by_cases hq:v≤T*|E j| <;> simp [hi,hq]
  · by_cases hi:T*|E i|≤u <;> by_cases hj:T*|E j|≤u <;> simp [hE,hi,hj]

theorem traceNorm_congr {A B:Matrix S S ℂ} (he:A=B) (hA:A.IsHermitian) (hB:B.IsHermitian):
    hermitianTraceNorm A hA=hermitianTraceNorm B hB:=by subst B; rfl

theorem hybrid_dephase_trace_upper (E:S→ℝ) (a:S→ℂ) (T u v:ℝ)
    (hd:∀ k,¬(T*|E k|≤u∧v≤T*|E k|)):
    (1/2)*hermitianTraceNorm (hybridDensity E a (fun k=>T*|E k|≤u) (fun k=>v≤T*|E k|)-dephaseDensity E a)
      ((hybridDensity_hermitian _ _ _ _).sub (real_dephase_psd E a).isHermitian)≤
    (∑ k,if T*|E k|≤u then Complex.normSq (a k) else 0)+
      (1/2)*(∑ k,if T*|E k|≤u∨v≤T*|E k| then 0 else Complex.normSq (a k)) := by
  let P:S→Prop:=fun k=>T*|E k|≤u
  let Q:S→Prop:=fun k=>v≤T*|E k|
  let A:=dephaseDensity (fun _:S=>()) (maskedAmplitude a P)
  let B:=dephaseDensity E (maskedAmplitude a (fun k=>¬Q k))
  have hA:A.PosSemidef:=by unfold A; rw [←groupDensity]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hB:B.PosSemidef:=real_dephase_psd _ _
  have he:hybridDensity E a P Q-dephaseDensity E a=A-B:=hybrid_dephase_split E a T u v hd
  have hnorm := traceNorm_psd_sub_le A B hA hB
  have htA:A.trace.re=∑ k,if P k then Complex.normSq (a k) else 0:=by
    unfold A; rw [dephase_trace_mass]; simp [maskedAmplitude,apply_ite]
  have htB:B.trace.re=(∑ k,if P k then Complex.normSq (a k) else 0)+
      ∑ k,if P k∨Q k then 0 else Complex.normSq (a k):=by
    unfold B
    rw [dephase_trace_mass,←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have h := hd k
    change ¬(P k∧Q k) at h
    by_cases hp:P k <;> by_cases hq:Q k <;> simp_all [maskedAmplitude]
  rw [htA,htB] at hnorm
  have hg := mul_le_mul_of_nonneg_left hnorm (show (0:ℝ)≤1/2 by norm_num)
  change (1/2)*hermitianTraceNorm (hybridDensity E a P Q-dephaseDensity E a) _≤_
  have hh : hermitianTraceNorm (hybridDensity E a P Q-dephaseDensity E a)
      ((hybridDensity_hermitian E a P Q).sub (real_dephase_psd E a).isHermitian) =
      hermitianTraceNorm (A-B) (hA.isHermitian.sub hB.isHermitian) := traceNorm_congr he _ _
  rw [hh]
  linarith

#print axioms traceNorm_sub_le
#print axioms traceNorm_psd_sub_le
#print axioms hybrid_dephase_trace_upper
end FractalArithmetic
