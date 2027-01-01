import FractalArithmeticPolynomial
noncomputable section
open Filter
open scoped Topology
namespace FractalArithmetic

theorem polynomial_gamma_fast (C:ℝ) (d:ℕ) :
    Tendsto (fun n:ℕ=>((n:ℝ)+1)^d*(2/(gamma C n*Real.exp (Real.sqrt (Real.sqrt n))))) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩:=exists_nat_ge C
  have h := (polynomial_quarter_exp (d+k)).const_mul (2*Real.exp C)
  simp only [mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [] with n
    exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (mul_nonneg (gamma_pos C n).le (Real.exp_pos _).le))
  · filter_upwards [] with n
    have hn : 1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hnp : 0<(n:ℝ)+1:=by positivity
    have he : 2/(gamma C n*Real.exp (Real.sqrt (Real.sqrt n))) =
      (2*Real.exp C)*(((n:ℝ)+1)^C*Real.exp (-Real.sqrt (Real.sqrt n))) := by
      unfold gamma
      rw [Real.exp_neg,Real.exp_neg,Real.rpow_def_of_pos hnp,
        show C*(1+Real.log ((n:ℝ)+1))=C+Real.log ((n:ℝ)+1)*C by ring,Real.exp_add]
      simp [div_eq_mul_inv,mul_assoc,mul_comm]
    rw [he,pow_add]
    calc
      _ = (2*Real.exp C)*(((n:ℝ)+1)^d*(((n:ℝ)+1)^C*Real.exp (-Real.sqrt (Real.sqrt n)))):=by ring
      _ ≤ (2*Real.exp C)*(((n:ℝ)+1)^d*(((n:ℝ)+1)^k*Real.exp (-Real.sqrt (Real.sqrt n)))) := by
        gcongr
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn hk
      _ = _ :=by ring

theorem polynomial_gamma_max (C:ℝ) (d:ℕ) :
    Tendsto (fun n:ℕ=>((n:ℝ)+1)^d*max (2*Real.exp (-Real.sqrt (Real.sqrt n)))
      (2/(gamma C n*Real.exp (Real.sqrt (Real.sqrt n))))) atTop (𝓝 0) := by
  have h₁ := (polynomial_quarter_exp d).const_mul 2
  simp only [mul_zero] at h₁
  have h₂ := polynomial_gamma_fast C d
  have h:=h₁.max h₂
  simp only [max_self] at h
  apply h.congr'
  filter_upwards [] with n
  rw [mul_max_of_nonneg _ _ (by positivity)]
  congr 1
  ring

#print axioms polynomial_gamma_fast
#print axioms polynomial_gamma_max
end FractalArithmetic
