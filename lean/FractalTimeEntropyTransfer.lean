import FractalTimeBallSize
import FractalTimeWordConcentration
import FractalFiniteInfoEntropyContinuity
import FractalInformationBounds
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology
namespace FractalTimeCLT
open FractalEntropyFinite FractalFiniteInfoEntropy FractalInformationBounds

/-- L1 convergence suffices for the spatial Shannon entropy per site,
even with exponentially many positions. -/
theorem word_entropy_l1_transfer {V:Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (p q:(n:ℕ)→(Fin n→V)→ℝ)
    (hp:∀ n y,0≤p n y) (hq:∀ n y,0≤q n y)
    (hp1:∀ n y,p n y≤1) (hq1:∀ n y,q n y≤1)
    (h:Tendsto (fun n=>∑ y,|p n y-q n y|) atTop (𝓝 0)) :
    Tendsto (fun n=> (entropy (p n)-entropy (q n))/(n:ℝ)) atTop (𝓝 0) := by
  let δ := fun n=>∑ y,|p n y-q n y|
  have hδ:Tendsto δ atTop (𝓝 0):=h
  have hneg : Tendsto (fun n=>Real.negMulLog (δ n)) atTop (𝓝 0) := by
    have h' := Real.continuous_negMulLog.continuousAt.tendsto.comp hδ
    simpa [Function.comp_def] using h'
  have hdiv : Tendsto (fun n=>Real.negMulLog (δ n)/(n:ℝ)) atTop (𝓝 0) := by
    have hh:=hneg.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa [div_eq_mul_inv] using hh
  have hcoef:Tendsto (fun n:ℕ=>Real.log (Fintype.card V:ℝ)+(n:ℝ)⁻¹) atTop (𝓝 (Real.log (Fintype.card V:ℝ))) := by
    simpa using (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))
  have hb:=hdiv.add (hδ.mul hcoef)
  simp only [zero_mul,add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb.neg hb
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
    have hs:= entropy_l1_dimension (p n) (q n) (hp n) (hq n) (hp1 n) (hq1 n)
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hs
    have hh := (abs_le.mp hs).1
    apply (le_div_iff₀ hn').2
    dsimp [δ] at *
    field_simp
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
    have hs:= entropy_l1_dimension (p n) (q n) (hp n) (hq n) (hp1 n) (hq1 n)
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hs
    have hh := (abs_le.mp hs).2
    apply (div_le_iff₀ hn').2
    dsimp [δ] at *
    field_simp
    nlinarith

#print axioms word_entropy_l1_transfer
end FractalTimeCLT
