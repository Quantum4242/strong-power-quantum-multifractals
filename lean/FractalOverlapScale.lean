import FractalOverlapLikelihoodMix

/-! The logarithmic Fisher scale used for moderate deviations and the
explicit comparison of power-index bounds with polynomial tail terms. -/
noncomputable section
open Classical Finset Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace FractalOverlap

def nreal (n:ℕ) : ℝ := (n:ℝ)+2
def radius (n:ℕ) : ℝ := Real.sqrt (Real.log (nreal n)/nreal n)

lemma nreal_pos (n:ℕ):0<nreal n:=by unfold nreal; positivity
lemma nreal_gt_one (n:ℕ):1<nreal n:=by
  unfold nreal
  have h:(0:ℝ)≤n:=by positivity
  linarith
lemma radius_pos (n:ℕ):0<radius n := Real.sqrt_pos.mpr (div_pos (Real.log_pos (nreal_gt_one n)) (nreal_pos n))
lemma radius_sq (n:ℕ):radius n^2=Real.log (nreal n)/nreal n :=
  Real.sq_sqrt (div_nonneg (Real.log_pos (nreal_gt_one n)).le (nreal_pos n).le)
lemma nreal_radius_sq (n:ℕ):nreal n*radius n^2=Real.log (nreal n) := by
  rw [radius_sq]; field_simp [ne_of_gt (nreal_pos n)]
lemma nreal_cast_card (n:ℕ):(Fintype.card (Fin (n+2)):ℝ)=nreal n:=by simp [nreal]

lemma nreal_atTop : Tendsto nreal atTop atTop := by
  unfold nreal
  simpa [Function.comp_def,Nat.cast_add] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2))

lemma radius_zero : Tendsto radius atTop (𝓝 0) := by
  have h : Tendsto (fun t:ℝ=>Real.log t/t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  unfold radius
  simpa [Function.comp_def] using (h.comp nreal_atTop).sqrt

lemma radius_mul_zero (a:ℝ) : Tendsto (fun n=>a*radius n) atTop (𝓝 0) := by
  simpa using radius_zero.const_mul a

lemma exp_radius_power (a:ℝ) (n:ℕ) :
    Real.exp (a*nreal n*radius n^2)=(nreal n)^a := by
  rw [mul_assoc,nreal_radius_sq,Real.rpow_def_of_pos (nreal_pos n),mul_comm a]

lemma kinetic_power (c δ:ℝ) (n:ℕ) :
    kineticEnvelope (Fin (n+2)) (c*radius n) δ=(nreal n)^(c^2/(2*(1-δ))) := by
  unfold kineticEnvelope
  rw [nreal_cast_card,←exp_radius_power]
  congr 1
  ring

lemma separation_power (A R B:ℝ) (n:ℕ) :
    separationEnvelope (Fin (n+2)) (A*radius n) (R*radius n) B=(nreal n)^(-(A-R)^2/(4*B^2)) := by
  unfold separationEnvelope
  rw [nreal_cast_card,←exp_radius_power]
  congr 1
  ring

lemma tailError_power (V:Type*) [Fintype V] (a:ℝ) (n:ℕ) :
    tailError V (Fin (n+2)) (a*radius n) =
      (Fintype.card V:ℝ)*2*(nreal n)^(-a^2/4) := by
  unfold tailError
  rw [nreal_cast_card,←exp_radius_power]
  congr 1
  congr 1
  ring

/-- A fixed finite net yields eventual power tail bound at any exponent
strictly below its Fisher quadratic rate. -/
lemma radial_tail_power (κ C B a:ℝ) (ha:a<(κ*C)^2/2) :
    ∀ᶠ n:ℕ in atTop,
      Real.exp (nreal n*(-(κ*(C*radius n))^2/2+(κ*(C*radius n))^3*B^3))
        ≤ (nreal n)^(-a) := by
  have hz : Tendsto (fun n=>(κ*C)^3*B^3*radius n) atTop (𝓝 0) :=
    radius_mul_zero _
  have h:=hz.eventually (eventually_lt_nhds (show 0<(κ*C)^2/2-a by linarith))
  filter_upwards [h] with n hn
  rw [←exp_radius_power,Real.exp_le_exp]
  have hcoef:-(κ*C)^2/2+(κ*C)^3*B^3*radius n≤ -a:=by linarith
  have hpos:0≤nreal n*radius n^2:=mul_nonneg (nreal_pos n).le (sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_right hcoef hpos
  convert hh using 1 <;> ring

lemma power_zero (a:ℝ) (ha:a<0) :
    Tendsto (fun n=>(nreal n)^a) atTop (𝓝 0) := by
  have h:= (tendsto_rpow_neg_atTop (show 0< -a by linarith)).comp nreal_atTop
  simpa [Function.comp_def] using h

lemma scaled_power_zero (C a:ℝ) (ha:a<0) :
    Tendsto (fun n=>C*(nreal n)^a) atTop (𝓝 0) := by
  simpa using (power_zero a ha).const_mul C

/-- Explicit upper/lower power consequences of positive regular variation,
recorded here as the log-index property. This interface isolates rather than
hides the separate analytic regular-variation reduction. -/
def LogIndex (M:ℕ→ℝ) (d:ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ n in atTop, (nreal n)^(-d/2-ε)≤M n ∧ M n≤(nreal n)^(-d/2+ε)

lemma logIndex_eventually_pos (M:ℕ→ℝ) (d:ℝ) (h:LogIndex M d) :
    ∀ᶠ n in atTop, 0<M n := by
  filter_upwards [h 1 zero_lt_one] with n hn
  exact (Real.rpow_pos_of_pos (nreal_pos n) _).trans_le hn.1

lemma power_times_logIndex (M:ℕ→ℝ) (d a:ℝ) (ha:a<d/2) (h:LogIndex M d) :
    Tendsto (fun n=>(nreal n)^a*M n) atTop (𝓝 0) := by
  let ε:ℝ:=(d/2-a)/2
  have he:0<ε:=by unfold ε; linarith
  have hz : Tendsto (fun n=>(nreal n)^(a-d/2+ε)) atTop (𝓝 0) :=
    power_zero _ (by unfold ε; linarith)
  apply squeeze_zero' _ _ hz
  · filter_upwards [logIndex_eventually_pos M d h] with n hn
    exact mul_nonneg (Real.rpow_nonneg (nreal_pos n).le _) hn.le
  · filter_upwards [h ε he] with n hn
    calc
      _≤(nreal n)^a*(nreal n)^(-d/2+ε) :=
        mul_le_mul_of_nonneg_left hn.2 (Real.rpow_nonneg (nreal_pos n).le _)
      _=_:=by rw [←Real.rpow_add (nreal_pos n)]; congr 1; ring

lemma power_over_logIndex (M:ℕ→ℝ) (d a:ℝ) (ha:d/2<a) (h:LogIndex M d) :
    Tendsto (fun n=>(nreal n)^(-a)/M n) atTop (𝓝 0) := by
  let ε:ℝ:=(a-d/2)/2
  have he:0<ε:=by unfold ε; linarith
  have hz : Tendsto (fun n=>(nreal n)^(-a+d/2+ε)) atTop (𝓝 0) :=
    power_zero _ (by unfold ε; linarith)
  apply squeeze_zero' _ _ hz
  · filter_upwards [logIndex_eventually_pos M d h] with n hn
    exact div_nonneg (Real.rpow_nonneg (nreal_pos n).le _) hn.le
  · filter_upwards [h ε he] with n hn
    calc
      _≤(nreal n)^(-a)/(nreal n)^(-d/2-ε):=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (nreal_pos n).le _) (Real.rpow_pos_of_pos (nreal_pos n) _) hn.1
      _=_:=by rw [←Real.rpow_sub (nreal_pos n)]; congr 1; ring

#print axioms radius_zero
#print axioms kinetic_power
#print axioms separation_power
#print axioms tailError_power
#print axioms radial_tail_power
#print axioms power_times_logIndex
#print axioms power_over_logIndex
end FractalOverlap
