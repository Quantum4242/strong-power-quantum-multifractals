import FractalFiniteInfoRenyiFastMean
import FractalFiniteInfoRenyiMeasurable
set_option maxHeartbeats 600000
noncomputable section
open Classical Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalPurity FractalCesaro
variable {S R:Type*} [Fintype S] [Fintype R]

lemma purity_continuous (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ):
    Continuous (fun t=>purity E F a b t):=by
  simp_rw [purity_quad]
  exact continuous_finsetSum _ (fun x _=>continuous_const.mul (continuous_phase _))

lemma purity_norm_bound (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ):
    ‖purity E F a b t‖≤∑ x:GapQuad S R,qMass a b x:=by
  rw [purity_quad]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro x _
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (qMass_nonneg _ _ _)]

lemma purity_integrable (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ):
    Integrable (fun v=>purity E F a b (T*v)) ν:=
  (integrable_const (∑ x:GapQuad S R,qMass a b x)).mono'
    ((purity_continuous E F a b).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun v=>purity_norm_bound E F a b (T*v))
lemma purity_re_nonneg (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ):
    0≤(purity E F a b t).re:=by
  unfold purity
  simp only [Complex.re_sum,Complex.ofReal_re]
  exact sum_nonneg fun i _=>sum_nonneg fun j _=>Complex.normSq_nonneg _
lemma observedPurity_re (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (T:ℝ):
    (observedPurity ν E F a b T).re=∫ v,(purity E F a b (T*v)).re ∂ν:=by
  unfold observedPurity
  exact (integral_re (purity_integrable ν E F a b T)).symm
#print axioms purity_integrable
#print axioms observedPurity_re
end FractalFiniteInfoEntropy
