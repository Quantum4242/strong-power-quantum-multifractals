import FractalFisherHaar
import FractalLatentCircle

/-! Identify the explicit small-ball geometry with the actual mixture
representation of the C4 strong-power Cesàro position law. -/
noncomputable section
open Real Set Filter MeasureTheory Finset Classical
open scoped Topology ENNReal
namespace FractalFisher

theorem haar_eq_latent : circleHaar = FractalLatent.circleLaw := rfl

theorem law_eq_latent : circleLaw = FractalLatent.latent := rfl

def componentPrior (d : Fin 4) : Measure (Fin 4 → ℝ) :=
    Measure.map (FractalLatent.latent d) FractalLatent.circleLaw

lemma latent_measurable (d : Fin 4) : Measurable (FractalLatent.latent d) := by
  apply measurable_pi_lambda
  exact fun y => (FractalLatent.latent_continuous d y).measurable

instance (d:Fin 4) : IsProbabilityMeasure (componentPrior d) := by
  constructor
  rw [componentPrior,Measure.map_apply (latent_measurable d) MeasurableSet.univ,preimage_univ,measure_univ]

def fullPrior (d:Fin 4) : Measure (Fin 4 → ℝ) :=
  (1/2:ℝ≥0∞) • (componentPrior d + componentPrior (FractalSwitch.move false d))

instance (d:Fin 4) : IsProbabilityMeasure (fullPrior d) := by
  constructor
  rw [fullPrior,Measure.smul_apply,Measure.add_apply,measure_univ,measure_univ]
  change (1/2:ℝ≥0∞) * (1+1)=1
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def ballSet (s : ℝ) : Set (Fin 4 → ℝ) := {p | fisher p ≤ s}

lemma ballSet_measurable (s : ℝ) : MeasurableSet (ballSet s) := by
  unfold ballSet fisher fisherSq
  apply measurableSet_le <;> fun_prop

def fullBall (d : Fin 4) (s : ℝ) : ℝ := (fullPrior d (ballSet s)).toReal

theorem component_ball_eq (d : Fin 4) (s : ℝ) :
    (componentPrior d (ballSet s)).toReal = circleBall d s := by
  unfold componentPrior circleBall
  rw [Measure.map_apply (latent_measurable d) (ballSet_measurable s)]
  rw [haar_eq_latent,law_eq_latent]
  rfl

theorem full_ball_eq (d : Fin 4) (s : ℝ) :
    fullBall d s = (circleBall d s + circleBall (FractalSwitch.move false d) s)/2 := by
  unfold fullBall fullPrior
  rw [Measure.smul_apply,Measure.add_apply,smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      component_ball_eq,component_ball_eq]
  norm_num
  ring

theorem actual_prior_ball_limit (d : Fin 4) :
    Tendsto (fun s : ℝ => fullBall d s / sqrt s) (𝓝[>] 0)
      (𝓝 (2 / (π * sqrt (sqrt 3)))) := by
  have h := ((circle_ball_limit d).add (circle_ball_limit (FractalSwitch.move false d))).div_const 2
  simp_rw [show 2 / (π * sqrt (sqrt 3)) + 2 / (π * sqrt (sqrt 3))=
    2 * (2 / (π * sqrt (sqrt 3))) by ring,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at h
  refine h.congr fun s=>?_
  rw [full_ball_eq]
  ring

section ActualPosition
variable {K:Type*} [Fintype K]
def wordProb (y:K→Fin 4) (p:Fin 4→ℝ) : ℝ := ∏ i,p (y i)

lemma wordProb_measurable (y:K→Fin 4) : Measurable (wordProb y) := by
  unfold wordProb
  fun_prop

lemma wordProb_integrable (d:Fin 4) (y:K→Fin 4) :
    Integrable (wordProb y) (componentPrior d) := by
  unfold componentPrior
  rw [integrable_map_measure (wordProb_measurable y).aestronglyMeasurable (latent_measurable d).aemeasurable]
  apply Continuous.integrable_of_hasCompactSupport
  · unfold wordProb
    exact continuous_finsetProd _ (fun _ _ => FractalLatent.latent_continuous _ _)
  · exact HasCompactSupport.of_compactSpace _

lemma wordProb_component (d:Fin 4) (y:K→Fin 4) :
    (∫ p, wordProb y p ∂componentPrior d) =
      (∫ z:Circle, ∏ i,FractalLatent.latent d z (y i) ∂FractalLatent.circleLaw) := by
  unfold componentPrior
  rw [integral_map (latent_measurable d).aemeasurable (wordProb_measurable y).aestronglyMeasurable]
  rfl

theorem actual_position_prior (d:Fin 4) (y:K→Fin 4) :
    FractalSwitch.P (fun _=>d) y = ∫ p, wordProb y p ∂fullPrior d := by
  rw [FractalLatent.c4_mixture,fullPrior,integral_smul_measure,
    integral_add_measure (wordProb_integrable _ _) (wordProb_integrable _ _),
    wordProb_component,wordProb_component]
  change _ = ((1/2:ℝ≥0∞).toReal) • _
  simp
  ring

end ActualPosition

#print axioms full_ball_eq
#print axioms actual_prior_ball_limit
#print axioms actual_position_prior
end FractalFisher
