import FractalArithmeticTraceCesaro
noncomputable section
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ComplexConjugate Matrix ComplexOrder
namespace FractalArithmetic
open FractalTimeGrouping FractalFiniteInfoEntropy FractalDensitySpectrum FractalWindowKernel FractalTimeCLT FractalEmpirical FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {S:Type*} [Fintype S] [DecidableEq S]

theorem traceNorm_diff_triangle (A B C:Matrix S S ℂ) (hA:A.IsHermitian) (hB:B.IsHermitian) (hC:C.IsHermitian):
    hermitianTraceNorm (A-C) (hA.sub hC)≤
      hermitianTraceNorm (A-B) (hA.sub hB)+hermitianTraceNorm (B-C) (hB.sub hC) := by
  let U:=diagonalizingReadout (A-C) (hA.sub hC)
  have hU:=diagonalizingReadout_isometry (A-C) (hA.sub hC)
  rw [traceNorm_diagonalizing (A-C) (hA.sub hC)]
  change (∑ x,‖(U*(A-C)*Uᴴ) x x‖)≤_
  have h₁:=traceNorm_diagonal_le (A-B) (hA.sub hB) U hU
  have h₂:=traceNorm_diagonal_le (B-C) (hB.sub hC) U hU
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply] at h₁ h₂ ⊢
  calc
    _≤∑ x,(‖(U*A*Uᴴ) x x-(U*B*Uᴴ) x x‖+‖(U*B*Uᴴ) x x-(U*C*Uᴴ) x x‖):=
      sum_le_sum fun x _=>norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤_:=by rw [sum_add_distrib]; exact add_le_add h₁ h₂

def cesaroTraceDistance (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T:ℝ):ℝ :=
  (1/2)*hermitianTraceNorm (timedDensity ν E a T-dephaseDensity E a)
    ((timedDensity_hermitian ν E a T).sub (real_dephase_psd E a).isHermitian)

theorem cesaroTraceDistance_upper (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T u v:ℝ)
    (hd:∀ k,¬(T*|E k|≤u∧v≤T*|E k|)):
    cesaroTraceDistance ν E a T≤hybridTraceDistance ν E a T u v+
      (∑ k,if T*|E k|≤u then Complex.normSq (a k) else 0)+
      (1/2)*(∑ k,if T*|E k|≤u∨v≤T*|E k| then 0 else Complex.normSq (a k)) := by
  have h:=traceNorm_diff_triangle (timedDensity ν E a T)
    (hybridDensity E a (fun k=>T*|E k|≤u) (fun k=>v≤T*|E k|)) (dephaseDensity E a)
    (timedDensity_hermitian ν E a T) (hybridDensity_hermitian _ _ _ _) (real_dephase_psd E a).isHermitian
  have h':=hybrid_dephase_trace_upper E a T u v hd
  unfold cesaroTraceDistance hybridTraceDistance hybridErrorMatrix
  linarith

theorem cesaroTraceDistance_lower (ν:Measure ℝ) (E:S→ℝ) (a:S→ℂ) (T:ℝ)
    (U:Matrix S S ℂ) (hU:Uᴴ*U=1):
    (1/2)*(∑ x,‖(U*timedDensity ν E a T*Uᴴ) x x-(U*dephaseDensity E a*Uᴴ) x x‖)≤
      cesaroTraceDistance ν E a T := by
  unfold cesaroTraceDistance
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h:=traceNorm_diagonal_le (timedDensity ν E a T-dephaseDensity E a)
    ((timedDensity_hermitian ν E a T).sub (real_dephase_psd E a).isHermitian) U hU
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply] using h

/-- If any orthonormal basis measurement attains the normal-CDF TV
profile, the actual density matrix trace distance has that same
profile. The upper estimate is unconditional apart from the spectral
and timing hypotheses, and invisible zero eigenvalues are allowed. -/
theorem realAlg_ac_cesaro_trace_profile {d:ℕ} (hd:0<d) (e:Fin d→ℝ) (he:∀ i,IsIntegral ℚ (e i))
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hE:∀ i,b i≠0→e i≠0)
    (hvar:0<FractalIIDMoments.variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |e j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (U:(n:ℕ)→Matrix (Fin n→Fin d) (Fin n→Fin d) ℂ) (hU:∀ n,(U n)ᴴ*U n=1)
    (hTV:Tendsto (fun n=> (1/2)*∑ x,‖(U n*timedDensity ν
      (fun w:Fin n→Fin d=>c n*(∏ i,e (w i))) (wordAmp b)
      (criticalClock (fun i=>Complex.normSq (b i)) e c s n)*(U n)ᴴ) x x-
      (U n*dephaseDensity (fun w:Fin n→Fin d=>c n*(∏ i,e (w i))) (wordAmp b)*(U n)ᴴ) x x‖)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal))):
    Tendsto (fun n=>cesaroTraceDistance ν (fun w:Fin n→Fin d=>c n*(∏ i,e (w i)))
      (wordAmp b) (criticalClock (fun i=>Complex.normSq (b i)) e c s n))
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
  let p:=fun i=>Complex.normSq (b i)
  let T:=criticalClock p e c s
  let r:=fun n:ℕ=>Real.sqrt (Real.sqrt (n:ℝ))
  let E:=fun n (w:Fin n→Fin d)=>c n*(∏ i,e (w i))
  let a:=fun n (w:Fin n→Fin d)=>wordAmp b w
  have he':∀ i,p i≠0→e i≠0:=fun i hi=>hE i (fun h=>hi (by simp [p,h]))
  have hhyb := visible_realAlg_ac_trace_limit hd e he b hb hE hvar c hc s ν hac
  have hslow:Tendsto (fun n=>∑ k:Fin n→Fin d,if T n*|E n k|≤Real.exp (-r n) then Complex.normSq (a n k) else 0)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
    apply (critical_slow_mass p e (fun _=>Complex.normSq_nonneg _) hb hvar he' c hc s).congr'
    filter_upwards [] with n
    simp [T,E,a,r,abs_mul,abs_of_pos (hc n),←mul_assoc,wordAmp_normSq,p]
  have hshell:Tendsto (fun n=>∑ k:Fin n→Fin d,if T n*|E n k|≤Real.exp (-r n)∨Real.exp (r n)≤T n*|E n k| then 0
      else Complex.normSq (a n k)) atTop (𝓝 0) := by
    apply (critical_shell_mass p e (fun _=>Complex.normSq_nonneg _) hb hvar he' c hc s).congr'
    filter_upwards [] with n
    apply sum_congr rfl
    intro k hk
    simp only [show T n*|E n k|=T n*c n*|(∏ i,e (k i))| by simp [E,abs_mul,abs_of_pos (hc n),mul_assoc]]
    change (if Real.exp (-r n)<T n*c n*|(∏ i,e (k i))| ∧
      T n*c n*|(∏ i,e (k i))|<Real.exp (r n) then prob p k else 0)=
      (if T n*c n*|(∏ i,e (k i))|≤Real.exp (-r n)∨Real.exp (r n)≤T n*c n*|(∏ i,e (k i))|
       then 0 else Complex.normSq (a n k))
    by_cases h1:T n*c n*|(∏ i,e (k i))|≤Real.exp (-r n)
    · simp [h1,not_lt_of_ge h1]
    by_cases h2:Real.exp (r n)≤T n*c n*|(∏ i,e (k i))|
    · simp [h2,not_lt_of_ge h2]
    simp [h1,h2,lt_of_not_ge h1,lt_of_not_ge h2,a,wordAmp_normSq,p]
  have hupper: Tendsto (fun n=>hybridTraceDistance ν (E n) (a n) (T n) (Real.exp (-r n)) (Real.exp (r n))+
      (∑ k,if T n*|E n k|≤Real.exp (-r n) then Complex.normSq (a n k) else 0)+
        (1/2)*(∑ k,if T n*|E n k|≤Real.exp (-r n)∨Real.exp (r n)≤T n*|E n k| then 0
          else Complex.normSq (a n k))) atTop (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
    exact (by simpa using (hhyb.add hslow).add (hshell.const_mul (1/2:ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hTV hupper
  · filter_upwards [] with n
    exact cesaroTraceDistance_lower ν (E n) (a n) (T n) (U n) (hU n)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply cesaroTraceDistance_upper
    intro k h
    have hr:0<r n:=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    exact (not_le_of_gt (Real.exp_lt_exp.mpr (show -(r n)<r n by linarith))) (h.2.trans h.1)

#print axioms traceNorm_diff_triangle
#print axioms cesaroTraceDistance_upper
#print axioms realAlg_ac_cesaro_trace_profile
end FractalArithmetic
