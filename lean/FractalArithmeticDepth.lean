import FractalArithmeticGroupedPoly
noncomputable section
open Filter Asymptotics Real
open scoped Topology
namespace FractalArithmetic

theorem log_depth_over_scale (a:ℕ→ℕ) (scale:ℕ→ℝ) (σ α:ℝ)
    (hσ:0<σ) (hs:∀ n,0<scale n) (ha:Tendsto a atTop atTop) (hscale:Tendsto scale atTop atTop)
    (hcut:Tendsto (fun n=>σ*Real.sqrt (a n:ℝ)/scale n) atTop (𝓝 α)) :
    Tendsto (fun n=>Real.log ((a n:ℝ)+1)/scale n) atTop (𝓝 0) := by
  have hsmall: Tendsto (fun x:ℝ=>Real.log x/Real.sqrt x) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_iff_tendsto' (eventually_gt_atTop (0:ℝ) |>.mono fun x hx h=>False.elim ((Real.rpow_pos_of_pos hx _).ne' h))).mp
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2))
  have hA := hsmall.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hS:=hcut.const_mul σ⁻¹
  have hProd:=hA.mul hS
  simp only [zero_mul] at hProd
  have hlog:Tendsto (fun n=>Real.log (a n:ℝ)/scale n) atTop (𝓝 0) := by
    apply hProd.congr'
    filter_upwards [ha.eventually_ge_atTop 1] with n hn
    have hpos : 0<Real.sqrt (a n:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0<a n by omega))
    simp only [Function.comp_apply]
    field_simp
  have hconst:= (tendsto_inv_atTop_zero.comp hscale).const_mul (Real.log 2)
  simp only [mul_zero,Function.comp_apply] at hconst
  have hsum := hconst.add hlog
  simp only [zero_add] at hsum
  apply squeeze_zero' _ _ hsum
  · filter_upwards [] with n
    have hh:1≤(a n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) (a n)]
    exact div_nonneg (Real.log_nonneg hh) (hs n).le
  · filter_upwards [ha.eventually_ge_atTop 1] with n hn
    have hn':1≤(a n:ℝ):=by exact_mod_cast hn
    have hpos:0<(a n:ℝ)+1:=by positivity
    have hh := Real.log_le_log hpos (show (a n:ℝ)+1≤2*a n by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    simp only [div_eq_mul_inv]
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (hs n).le)

theorem gamma_log_error (C:ℝ) (hC:0≤C) (a b:ℕ→ℕ) (scale:ℕ→ℝ) (σ α β:ℝ)
    (hσ:0<σ) (hs:∀ n,0<scale n) (ha:Tendsto a atTop atTop) (hb:Tendsto b atTop atTop)
    (hscale:Tendsto scale atTop atTop)
    (hcutA:Tendsto (fun n=>σ*Real.sqrt (a n:ℝ)/scale n) atTop (𝓝 α))
    (hcutB:Tendsto (fun n=>σ*Real.sqrt (b n:ℝ)/scale n) atTop (𝓝 β)) :
    Tendsto (fun n=>(2*Real.log 2+|Real.log (gamma C (a n))|+|Real.log (gamma C (b n))|)/scale n)
      atTop (𝓝 0) := by
  have hA:= (log_depth_over_scale a scale σ α hσ hs ha hscale hcutA).const_mul C
  have hB:= (log_depth_over_scale b scale σ β hσ hs hb hscale hcutB).const_mul C
  have hconst := (tendsto_inv_atTop_zero.comp hscale).const_mul (2*Real.log 2+2*C)
  simp only [mul_zero] at hA hB hconst
  have h := (hconst.add hA).add hB
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [] with n
  have h₁:0≤Real.log ((a n:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (a n)])
  have h₂:0≤Real.log ((b n:ℝ)+1):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (b n)])
  simp only [gamma,Real.log_exp,abs_neg,abs_of_nonneg (mul_nonneg hC (by linarith : 0≤1+Real.log ((a n:ℝ)+1))),
    abs_of_nonneg (mul_nonneg hC (by linarith : 0≤1+Real.log ((b n:ℝ)+1))),Function.comp_apply]
  ring

#print axioms log_depth_over_scale
#print axioms gamma_log_error
end FractalArithmetic
