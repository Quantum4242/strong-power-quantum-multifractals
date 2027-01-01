import FractalFiniteInfoEntropyStrongQMI
import FractalFiniteInfoRenyiLimits
set_option maxHeartbeats 500000
noncomputable section
open Classical Finset Filter
open scoped Topology
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalOverlap
lemma gamma_square (G:ℝ) (n:ℕ):gamma G n*gamma G n=gamma (2*G) n:=by
  unfold gamma
  rw [←Real.exp_add]
  congr 1
  ring

lemma word_gap_error (G d C m:ℝ) (hC:0≤C) (hd:0≤d) (scale:ℕ→ℝ)
    (hscale:∀ᶠ n:ℕ in atTop,Real.sqrt (Real.sqrt (n:ℝ))≤scale n*m):
    ∀ᶠ n:ℕ in atTop,C/(gamma G n*gamma G n*Real.exp (scale n*m))≤Real.exp (-d*Real.log (nreal n)):=by
  obtain ⟨k,hk⟩:=exists_nat_ge d
  have ht: Tendsto (fun n:ℕ=>(2:ℝ)^k*C*(((n:ℝ)+1)^k*(2/(gamma (2*G) n*Real.exp (Real.sqrt (Real.sqrt n)))))) atTop (𝓝 0):=by
    simpa using (polynomial_gamma_fast (2*G) k).const_mul ((2:ℝ)^k*C)
  filter_upwards [hscale,ht.eventually (eventually_lt_nhds zero_lt_one)] with n hn hsmall
  have hpos:0<Real.exp (d*Real.log (nreal n)):=Real.exp_pos _
  have hpower:Real.exp (d*Real.log (nreal n))≤(2:ℝ)^k*((n:ℝ)+1)^k:=by
    calc
      _=(nreal n)^d:=by rw [Real.rpow_def_of_pos (nreal_pos n),mul_comm]
      _≤(nreal n)^(k:ℝ):=Real.rpow_le_rpow_of_exponent_le (nreal_gt_one _).le hk
      _≤_:=by
        rw [Real.rpow_natCast,←mul_pow]
        apply pow_le_pow_left₀ (nreal_pos n).le
        unfold nreal
        linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hden:gamma (2*G) n*Real.exp (Real.sqrt (Real.sqrt (n:ℝ)))≤gamma (2*G) n*Real.exp (scale n*m):=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hn) (gamma_pos _ _).le
  have hdenpos:0<gamma (2*G) n*Real.exp (Real.sqrt (Real.sqrt (n:ℝ))):=mul_pos (gamma_pos _ _) (Real.exp_pos _)
  have hco:C/(gamma (2*G) n*Real.exp (scale n*m))≤2*C/(gamma (2*G) n*Real.exp (Real.sqrt (Real.sqrt (n:ℝ)))):=
    (div_le_div_of_nonneg_left hC hdenpos hden).trans (div_le_div_of_nonneg_right (by linarith) hdenpos.le)
  rw [gamma_square,show -d*Real.log (nreal n)=-(d*Real.log (nreal n)) by ring,Real.exp_neg,←one_div]
  apply (le_div_iff₀ hpos).2
  have hbound:=mul_le_mul hco hpower hpos.le (div_nonneg (by positivity) hdenpos.le)
  apply hbound.trans
  convert hsmall.le using 1
  ring
#print axioms word_gap_error
end FractalFiniteInfoEntropy
