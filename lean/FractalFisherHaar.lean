import FractalFisherGeometry
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Circle

/-! Exact bridge from normalized Lebesgue measure on one angular period
to the normalized multiplicative Haar law used in the physical latent
measure, allowing the centered flat point to be at zero. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace FractalFisher

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def circleHaar : Measure Circle :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ :
    TopologicalSpace.PositiveCompacts Circle)

instance : IsProbabilityMeasure circleHaar := ⟨by unfold circleHaar; exact Measure.haarMeasure_self⟩
instance : circleHaar.IsMulLeftInvariant := by unfold circleHaar; infer_instance

def angular : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Icc (-π) π)

lemma addcircle_period :
    Measure.map (fun θ : ℝ => (θ : AddCircle (2 * π))) angular =
      AddCircle.haarAddCircle := by
  have hp := AddCircle.measurePreserving_mk (T := 2 * π) (-π)
  rw [show -π + 2 * π = π by ring,Measure.restrict_congr_set Ioc_ae_eq_Icc] at hp
  unfold angular
  rw [Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq, AddCircle.volume_eq_smul_haarAddCircle, smul_smul]
  rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_smul]

def addcirclePhase (a : AddCircle (2 * π)) : Circle := AddCircle.toCircle a

lemma phase_cont : Continuous addcirclePhase := AddCircle.continuous_toCircle

lemma phase_surj : Function.Surjective addcirclePhase := by
  intro z
  obtain ⟨t, ht⟩ := Circle.exp_surjective z
  refine ⟨(t : AddCircle (2*π)), ?_⟩
  unfold addcirclePhase
  rw [AddCircle.toCircle_apply_mk,div_self (by positivity : (2:ℝ)*π≠0),one_mul]
  exact ht

lemma phase_mul (a b : AddCircle (2 * π)) :
    addcirclePhase (a+b) = addcirclePhase a * addcirclePhase b := AddCircle.toCircle_add _ _

lemma circle_is_invariant :
    (Measure.map addcirclePhase AddCircle.haarAddCircle).IsMulLeftInvariant := by
  constructor
  intro g
  obtain ⟨x,hx⟩ := phase_surj g
  subst g
  rw [Measure.map_map (measurable_const_mul _) phase_cont.measurable]
  have he : ((fun z : Circle => addcirclePhase x * z) ∘ addcirclePhase) =
      addcirclePhase ∘ (x+·) := by
    funext a
    exact (phase_mul x a).symm
  rw [he, ←Measure.map_map phase_cont.measurable (measurable_const_add _),
    map_add_left_eq_self]

lemma circle_prob :
    IsProbabilityMeasure (Measure.map addcirclePhase AddCircle.haarAddCircle) :=
  ⟨by rw [Measure.map_apply phase_cont.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem phase_map_eq :
    Measure.map addcirclePhase AddCircle.haarAddCircle = circleHaar := by
  letI := circle_is_invariant
  letI := circle_prob
  unfold circleHaar
  apply symm
  apply (Measure.haarMeasure_eq_iff _ _).2
  exact measure_univ

theorem exp_map_eq : Measure.map (fun θ : ℝ => Circle.exp θ) angular = circleHaar := by
  have hq : Measurable (fun θ : ℝ => (θ : AddCircle (2 * π))) := by fun_prop
  have h : (fun θ : ℝ => Circle.exp θ) =
      addcirclePhase ∘ fun θ : ℝ => (θ : AddCircle (2 * π)) := by
    funext θ
    change Circle.exp θ = AddCircle.toCircle ↑θ
    rw [AddCircle.toCircle_apply_mk]
    congr 1
    have hp : 2 * π ≠ 0 := by positivity
    simp [hp]
  rw [h,←Measure.map_map phase_cont.measurable hq,addcircle_period,phase_map_eq]

def centeredPhase (θ : ℝ) : Circle := (-1 : Circle) * Circle.exp θ

lemma centered_cont : Continuous centeredPhase := by
  unfold centeredPhase
  fun_prop

theorem centered_map_eq : Measure.map centeredPhase angular = circleHaar := by
  have h : centeredPhase = (fun z : Circle => (-1 : Circle) * z) ∘
      (fun θ : ℝ => Circle.exp θ) := rfl
  rw [h,←Measure.map_map (measurable_const_mul _) Circle.exp.continuous.measurable,
    exp_map_eq,map_mul_left_eq_self]

def circleLaw (j : Fin 4) (z : Circle) (y : Fin 4) : ℝ :=
   if y=j then (5+3*(z:ℂ).re)/8 else (1-(z:ℂ).re)/8

theorem centered_law (j : Fin 4) (θ : ℝ) :
    circleLaw j (centeredPhase θ) = c4Law j θ := by
  funext y
  unfold circleLaw centeredPhase c4Law
  have hr : ((-1 : Circle) * Circle.exp θ : Circle).val.re = -cos θ := by
    simp only [Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.exp_re]
    simp
  rw [hr]
  split_ifs <;> ring

lemma measurable_fisher_circle (j : Fin 4) : Measurable (fun z => fisher (circleLaw j z)) := by
  unfold fisher fisherSq circleLaw
  fun_prop

def circleBall (j : Fin 4) (s : ℝ) : ℝ :=
  (circleHaar {z | fisher (circleLaw j z) ≤ s}).toReal

theorem circle_ball_eq (j : Fin 4) (s : ℝ) : circleBall j s = c4Ball j s := by
  unfold circleBall c4Ball
  rw [←centered_map_eq,Measure.map_apply centered_cont.measurable
    (measurableSet_le (measurable_fisher_circle j) measurable_const)]
  unfold angular
  rw [Measure.smul_apply,Measure.restrict_apply]
  · have he : centeredPhase ⁻¹' {z | fisher (circleLaw j z) ≤ s} ∩ Icc (-π) π =
        smallInterval j s := by
      ext θ
      simp [smallInterval, centered_law, and_comm]
    rw [he, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
    ring
  · exact centered_cont.measurable (measurableSet_le (measurable_fisher_circle j) measurable_const)

/-- Sharp small-ball limit directly on the physical latent phase circle. -/
theorem circle_ball_limit (j : Fin 4) :
    Tendsto (fun s : ℝ => circleBall j s / sqrt s) (𝓝[>] 0)
      (𝓝 (2 / (π * sqrt (sqrt 3)))) := by
  simpa only [circle_ball_eq] using c4_ball_limit j

#print axioms centered_map_eq
#print axioms centered_law
#print axioms circle_ball_eq
#print axioms circle_ball_limit
end FractalFisher
