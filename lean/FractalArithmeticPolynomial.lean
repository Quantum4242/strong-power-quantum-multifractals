import FractalArithmeticReturn
import FractalArithmeticRatio
noncomputable section
open Finset Classical Filter ProbabilityTheory
open scoped BigOperators Topology
namespace FractalArithmetic

def gamma (C:ℝ) (n:ℕ):ℝ := Real.exp (-(C*(1+Real.log ((n:ℝ)+1))))

theorem gamma_pos (C:ℝ) (n:ℕ):0<gamma C n:=Real.exp_pos _

/-- Polynomial lower gaps suffice as the quarter-root logarithmic shell
is wider than every fixed multiple of log n. -/
theorem gamma_fast (C:ℝ) (hC:0≤C) :
    Tendsto (fun n:ℕ=>2/(gamma C n*Real.exp (Real.sqrt (Real.sqrt n)))) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩:=exists_nat_ge C
  have h := (polynomial_quarter_exp d).const_mul (2*Real.exp C)
  simp only [mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [] with n
    exact div_nonneg (by norm_num) (mul_nonneg (gamma_pos C n).le (Real.exp_pos _).le)
  · filter_upwards [] with n
    have hn : 1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hnp : 0<(n:ℝ)+1:=by positivity
    have he : 2/(gamma C n*Real.exp (Real.sqrt (Real.sqrt n))) =
      (2*Real.exp C)*(((n:ℝ)+1)^C*Real.exp (-Real.sqrt (Real.sqrt n))) := by
      unfold gamma
      rw [Real.exp_neg,Real.exp_neg,Real.rpow_def_of_pos hnp]
      rw [show C*(1+Real.log ((n:ℝ)+1))=C+Real.log ((n:ℝ)+1)*C by ring,Real.exp_add]
      simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn hd

#print axioms gamma_fast
end FractalArithmetic
