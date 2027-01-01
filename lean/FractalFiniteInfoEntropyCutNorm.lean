import FractalFiniteInfoEntropyAlgebraicQMI

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments FractalTimeCLT
set_option backward.isDefEq.respectTransparency false
variable {V:Type*} [Fintype V]

def positiveCutScale (σ:ℝ) (n:ℕ):ℝ:=σ*Real.sqrt (max (n:ℝ) 1)

lemma positiveCutScale_pos (σ:ℝ) (hσ:0<σ) (n:ℕ):0<positiveCutScale σ n:=by
  unfold positiveCutScale
  exact mul_pos hσ (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))

lemma depth_tendsto (A:ℕ→ℕ) (η:ℝ) (hη:0<η)
    (hA:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η)):Tendsto A atTop atTop:=by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply (hA.pos_mul_atTop hη tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

lemma positiveCutScale_ratio (σ:ℝ) (hσ:0<σ) (A:ℕ→ℕ) (η:ℝ)
    (hA:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η)):
    Tendsto (fun n=>σ*Real.sqrt (A n:ℝ)/positiveCutScale σ n) atTop (𝓝 (Real.sqrt η)):=by
  apply (Real.continuous_sqrt.continuousAt.tendsto.comp hA).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold positiveCutScale
  change Real.sqrt ((A n:ℝ)/n)=_
  rw [max_eq_left (by exact_mod_cast hn), Real.sqrt_div (by positivity),mul_div_mul_left _ _ hσ.ne']

lemma positiveCutScale_margin (σ:ℝ) (hσ:0<σ) (q:ℝ) (hq:0<q):
    ∀ᶠ n:ℕ in atTop,Real.sqrt (Real.sqrt n)≤positiveCutScale σ n*q:=by
  filter_upwards [eventually_ge_atTop 1,quarter_width_ratio.eventually (gt_mem_nhds (mul_pos hσ hq))] with n hn he
  unfold positiveCutScale
  rw [max_eq_left (by exact_mod_cast hn)]
  have hp:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
  have hh:Real.sqrt (Real.sqrt n)<σ*q*Real.sqrt n:=(div_lt_iff₀ hp).mp he
  linarith

lemma complement_ratio (A B:ℕ→ℕ) (hAB:∀ n,A n+B n=n) (η:ℝ)
    (hA:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η)):
    Tendsto (fun n=>(B n:ℝ)/n) atTop (𝓝 (1-η)):=by
  apply (hA.const_sub 1).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh:(A n:ℝ)+(B n:ℝ)=n:=by exact_mod_cast hAB n
  field_simp
  linarith

lemma id_ratio : Tendsto (fun n:ℕ=>(n:ℝ)/n) atTop (𝓝 1):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_self (by exact_mod_cast hn.ne')).symm

#print axioms positiveCutScale_ratio
#print axioms positiveCutScale_margin
#print axioms complement_ratio
end FractalFiniteInfoEntropy
