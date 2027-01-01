import FractalFiniteInfoRenyiStrongWord
set_option maxHeartbeats 900000
noncomputable section
open Classical Filter MeasureTheory Set
open scoped Topology
namespace FractalFiniteInfoEntropy
open FractalOverlap
lemma real_log_ratio:Tendsto (fun n:ℕ=>Real.log (nreal n)/Real.log n) atTop (𝓝 1):=by
  have ht:Tendsto (fun n:ℕ=>Real.log 3/Real.log n) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using ht.const_add 1)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hp:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn)
    apply (le_div_iff₀ hp).2
    rw [one_mul]
    exact Real.log_le_log (by exact_mod_cast (by omega:0<n)) (by unfold nreal; linarith)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hp:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn)
    apply (div_le_iff₀ hp).2
    have hN:(1:ℝ)≤n:=by exact_mod_cast (by omega:1≤n)
    have hL:Real.log (nreal n)≤Real.log n+Real.log 3:=by
      rw [←Real.log_mul (by positivity : (n:ℝ)≠0) (by norm_num:(3:ℝ)≠0)]
      exact Real.log_le_log (nreal_pos _) (by unfold nreal; linarith)
    convert hL using 1
    field_simp [hp.ne']
    <;> ring

lemma normalized_log_transfer (ν:Measure ℝ) [IsProbabilityMeasure ν] (S:ℕ→ℝ→ℝ) (L:ℝ)
    (h:TendstoInMeasure ν (fun n v=>S n v/Real.log (nreal n)) atTop (fun _=>L))
    (he:Tendsto (fun n=>∫ v,S n v/Real.log (nreal n) ∂ν) atTop (𝓝 L)):
    TendstoInMeasure ν (fun n v=>S n v/Real.log n) atTop (fun _=>L) ∧
    Tendsto (fun n=>∫ v,S n v/Real.log n ∂ν) atTop (𝓝 L):=by
  let k:=fun n:ℕ=>Real.log (nreal n)/Real.log n
  have hk:Tendsto k atTop (𝓝 1):=real_log_ratio
  have hEq:∀ᶠ n in atTop,∀ v,S n v/Real.log n=k n*(S n v/Real.log (nreal n)):=by
    filter_upwards [eventually_gt_atTop 1] with n hn
    intro v
    unfold k
    field_simp [(logDepth_pos n).ne', (Real.log_pos (by exact_mod_cast hn:1<(n:ℝ))).ne']
  constructor
  · apply tendstoInMeasure_iff_measureReal_norm.2
    intro ε hε
    have hl: Tendsto (fun n=>|k n-1| * |L|) atTop (𝓝 0):=by simpa using ((hk.sub_const 1).abs.mul_const |L|)
    have hcut:= (tendstoInMeasure_iff_measureReal_norm.mp h) (ε/4) (by positivity)
    apply squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) _ hcut
    filter_upwards [hk.abs.eventually (eventually_lt_nhds (by norm_num: |(1:ℝ)|<2)),hl.eventually (eventually_lt_nhds (by positivity:0<ε/2)), hEq] with n hn hL hh
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro v hv
    by_contra hv'
    have hV:|S n v/Real.log (nreal n)-L|<ε/4:=by
      apply lt_of_not_ge
      intro hbad
      exact hv' (by simpa [Real.norm_eq_abs] using hbad)
    have heq:S n v/Real.log n-L=k n*(S n v/Real.log (nreal n)-L)+(k n-1)*L:=by rw [hh]; ring
    have hBound:|S n v/Real.log n-L|<ε:=by
      rw [heq]
      apply (abs_add_le _ _).trans_lt
      rw [abs_mul,abs_mul]
      nlinarith [mul_le_mul_of_nonneg_right hn.le (abs_nonneg (S n v/Real.log (nreal n)-L))]
    exact not_lt_of_ge (by simpa [Real.norm_eq_abs] using hv) hBound
  · have hp:=hk.mul he
    rw [one_mul] at hp
    apply hp.congr'
    filter_upwards [hEq] with n hn
    rw [←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v=>(hn v).symm)
#print axioms normalized_log_transfer
end FractalFiniteInfoEntropy
