import FractalSwitchBounds

noncomputable section
open FractalC4Limit FractalSignedLattice Real Filter
open scoped Topology
namespace FractalSwitch

def scale (n : ℕ) := √(3*π*n)
theorem tail_zero :
    Tendsto (fun n : ℕ => scale n * (3*(5/6:ℝ)^n)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ (5/6:ℝ)^2) (by norm_num)).const_mul (3*π)).sqrt.mul_const 3
  rw [mul_zero,Real.sqrt_zero,zero_mul] at h
  refine h.congr fun n => ?_
  rw [pow_one,←mul_assoc,←pow_mul,Nat.mul_comm,pow_mul,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  unfold scale
  ring

theorem even_return :
    Tendsto (fun n : ℕ => scale n * ret (even (n:=n))) atTop (𝓝 1) := by
  have h := grid_asymptotic.add tail_zero
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le grid_asymptotic h ?_ ?_
  · intro n
    change scale n * c4GridMoment n ≤ _
    rw [←even_fine]
    exact mul_le_mul_of_nonneg_left (sandwich _ even_abs).1 (sqrt_nonneg _)
  · intro n
    change scale n * _ ≤ scale n * c4GridMoment n + scale n * _
    rw [←mul_add,←even_fine]
    exact mul_le_mul_of_nonneg_left (sandwich _ even_abs).2 (sqrt_nonneg _)

lemma shift_one :
    Tendsto (fun n : ℕ => scale (n+1) * c4GridMoment n) atTop (𝓝 1) := by
  have h := grid_asymptotic.div ((tendsto_natCast_div_add_atTop (1:ℝ)).sqrt)
    (by norm_num : √(1:ℝ) ≠ 0)
  rw [sqrt_one,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  unfold scale
  push_cast
  rw [sqrt_mul (by positivity : 0 ≤ 3*π),sqrt_mul (by positivity : 0 ≤ 3*π),
      sqrt_div (by positivity)]
  field_simp

theorem odd_return :
    Tendsto (fun n : ℕ => scale (n+1) * ret (odd (n:=n))) atTop (𝓝 (1/2)) := by
  have hl := (grid_asymptotic.div_const 2).comp (tendsto_add_atTop_nat 1)
  have hu := (shift_one.div_const 2).add (tail_zero.comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · intro n
    change scale (n+1) * c4GridMoment (n+1) / 2 ≤ _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((lower _ odd_abs).trans (sandwich _ odd_abs).1) (sqrt_nonneg _)
  · intro n
    change _ ≤ scale (n+1) * c4GridMoment n / 2 + scale (n+1) * (3*(5/6:ℝ)^(n+1))
    rw [mul_div_assoc,←mul_add]
    exact mul_le_mul_of_nonneg_left ((sandwich _ odd_abs).2.trans
      (add_le_add_left (upper n) _)) (sqrt_nonneg _)

#print axioms tail_zero
#print axioms even_return
#print axioms shift_one
#print axioms odd_return
end FractalSwitch
