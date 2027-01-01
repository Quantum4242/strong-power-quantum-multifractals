import FractalOverlapC4
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalEmpirical FractalMixture FractalFisher

theorem actual_C4_sharp_overlap (v:Fin 4) :
    Tendsto (fun n => (∑ w:Fin (n+2)→Fin 4,min (FractalSwitch.P (fun _=>v) w) (prob uniform4 w)) /
            Real.sqrt (radius n)) atTop (𝓝 (2/(Real.pi*Real.sqrt (Real.sqrt 6)))) := by
  let a:ℝ:=Real.sqrt (1/2)
  let M:=priorMass (fullPrior v) sanitize uniform4
  have hsmall:=open_ball_power_limit v
  have hpow:Tendsto (fun s=>M s/s^(1/2:ℝ)) (𝓝[>] 0) (𝓝 closedConst):=by
    simpa only [Real.sqrt_eq_rpow] using hsmall
  have hsharp:=sharp_overlap_from_power_ball (fullPrior v) sanitize sanitize_measurable
    (fun p=> (sanitize_valid p).1) (fun p=> (sanitize_valid p).2) uniform4 uniform4_pos uniform4_sum
    (1/2) closedConst (by norm_num) closedConst_pos hpow
  have ha:0<a:=by dsimp [a]; positivity
  have hs:Tendsto (fun n=>a*radius n) atTop (𝓝[>] 0):=
    tendsto_nhdsWithin_iff.2 ⟨radius_mul_zero a,Eventually.of_forall (fun n=>mul_pos ha (radius_pos n))⟩
  have hm := hsmall.comp hs
  have hpos:∀ᶠ n in atTop,0<M (a*radius n):=by
    filter_upwards [hm.eventually (eventually_gt_nhds closedConst_pos)] with n hn
    change 0<M (a*radius n)/Real.sqrt (a*radius n) at hn
    exact (div_pos_iff.mp hn).resolve_right (fun h=>not_lt_of_ge (Real.sqrt_nonneg _) h.2) |>.1
  have hs' : Tendsto (fun n=>M (a*radius n)/Real.sqrt (radius n)) atTop (𝓝 (closedConst*Real.sqrt a)) := by
    apply (hm.mul_const (Real.sqrt a)).congr
    intro n
    change M (a*radius n)/Real.sqrt (a*radius n)*Real.sqrt a=_
    rw [Real.sqrt_mul ha.le]
    field_simp [ha.ne', (Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 (radius_pos n)).ne']
  have h:=hsharp.mul hs'
  rw [one_mul] at h
  have hconst: closedConst*Real.sqrt a=2/(Real.pi*Real.sqrt (Real.sqrt 6)):=by
    unfold closedConst a
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1), Real.sqrt_one,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    have he:Real.sqrt (Real.sqrt 3)*Real.sqrt (Real.sqrt 2)=Real.sqrt (Real.sqrt 6):=by
      rw [←Real.sqrt_mul (Real.sqrt_nonneg _),←Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
      norm_num
    rw [←he]
    ring
  rw [hconst] at h
  apply h.congr'
  filter_upwards [hpos] with n hn
  change overlap (K:=Fin (n+2)) (fullPrior v) sanitize uniform4 / M (a*radius n) *
    (M (a*radius n)/Real.sqrt (radius n)) = _
  rw [actual_overlap_eq]
  field_simp [hn.ne']
#print axioms actual_C4_sharp_overlap
end FractalOverlap
