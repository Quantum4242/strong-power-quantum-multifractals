import FractalFisherC5Global
import FractalLatentCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The observable C5 phase probability measure is the push-forward of
two independent Haar circle variables; its small-ball limit is the
global angular limit. -/
noncomputable section
open Real Set Filter MeasureTheory Finset Classical
open scoped Topology ENNReal
namespace FractalFisher

def c5Haar : Measure (Circle × Circle) := circleHaar.prod circleHaar

def c5Latent (z : Circle × Circle) (j : Fin 5) : ℝ :=
  Complex.normSq ((1 + 2*(c5A j:ℂ)*(z.1:ℂ) + 2*(c5B j:ℂ)*(z.2:ℂ))/5)

def c5Prior : Measure (Fin 5 → ℝ) := Measure.map c5Latent c5Haar

lemma c5Latent_cont : Continuous c5Latent := by
  apply continuous_pi
  intro j
  unfold c5Latent
  fun_prop

lemma c5Latent_angle (z:ℝ×ℝ) :
    c5Latent (Circle.exp z.1, Circle.exp z.2) = c5Prob z.1 z.2 := by
  funext j
  exact (c5Prob_amplitude _ _ _).symm

lemma c5_angular_prob : IsProbabilityMeasure angular := by
  constructor
  unfold angular
  rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_Icc,show π- -π=2*π by ring,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top


lemma c5Haar_angle : Measure.map (fun z:ℝ×ℝ => (Circle.exp z.1,Circle.exp z.2))
    (angular.prod angular) = c5Haar := by
  letI := c5_angular_prob
  unfold c5Haar
  rw [←exp_map_eq,Measure.map_prod_map _ _ Circle.exp.continuous.measurable Circle.exp.continuous.measurable]
  rfl

def c5Fisher (p:Fin 5→ℝ) : ℝ := ‖(WithLp.toLp 2 (fun j=>sqrt 5*(p j-1/5)) : EuclideanSpace ℝ (Fin 5))‖

lemma c5Fisher_cont : Continuous c5Fisher := by
  unfold c5Fisher
  apply Continuous.norm
  exact (PiLp.continuous_toLp 2 (fun _:Fin 5=>ℝ)).comp
    (continuous_pi (fun j=> continuous_const.mul ((continuous_apply j).sub continuous_const)))

def c5PriorBall (s:ℝ) : ℝ := (c5Prior {p|c5Fisher p≤s}).toReal

lemma c5_distance_angle (z:ℂ) : c5Distance z=c5Fisher (c5Prob z.re z.im) := by
  simp [c5Distance,c5Offset,c5Fisher]


lemma c5Haar_prob : IsProbabilityMeasure c5Haar := by
  unfold c5Haar
  infer_instance

set_option maxHeartbeats 700000 in
lemma c5Prior_ball_eq (s:ℝ) : c5PriorBall s=c5Ball s := by
  have hm : MeasurableSet {p:Fin 5→ℝ | c5Fisher p≤s} :=
    measurableSet_le c5Fisher_cont.measurable measurable_const
  unfold c5PriorBall c5Prior
  rw [Measure.map_apply c5Latent_cont.measurable hm,←c5Haar_angle,
    Measure.map_apply (by fun_prop) (c5Latent_cont.measurable hm)]
  have he : (fun z:ℝ×ℝ => (Circle.exp z.1,Circle.exp z.2)) ⁻¹'
      (c5Latent ⁻¹' {p | c5Fisher p≤s}) =
        Complex.measurableEquivRealProd.symm ⁻¹' {z:ℂ | c5Distance z≤s} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_setOf_eq,c5Latent_angle]
    change c5Fisher (c5Prob z.1 z.2)≤s ↔ c5Distance (⟨z.1,z.2⟩:ℂ)≤s
    rw [c5_distance_angle]
  rw [he]
  letI : IsProbabilityMeasure angular := c5_angular_prob
  have hme : MeasurableSet {z:ℂ|c5Distance z≤s}:=
      measurableSet_le c5Distance_cont.measurable measurable_const
  have hp : MeasurableSet (Complex.measurableEquivRealProd.symm ⁻¹'
      {z:ℂ|c5Distance z≤s}) := Complex.measurableEquivRealProd.symm.measurable hme
  unfold angular
  rw [Measure.prod_smul_left]
  rw [Measure.prod_smul_right,smul_smul,Measure.prod_restrict,Measure.smul_apply,
    Measure.restrict_apply hp]
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' {z:ℂ|c5Distance z≤s} ∩
      Icc (-π) π ×ˢ Icc (-π) π =
      Complex.measurableEquivRealProd.symm ⁻¹' globalSublevel c5Square c5Distance s := by
    ext z
    simp [globalSublevel,c5Square,Prod.le_def,and_assoc,and_comm,and_left_comm]
  rw [hpre]
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume:Measure ℝ).prod volume) (volume:Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hms : MeasurableSet (globalSublevel c5Square c5Distance s) := by
    exact c5Square_compact.measurableSet.inter hme
  rw [←Measure.map_apply hmp.measurable hms,hmp.map_eq]
  unfold c5Ball
  simp only [smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤2*π)]
  field_simp [Real.pi_ne_zero]
  ring

theorem c5_prior_ball_limit :
    Tendsto (fun s:ℝ=>c5PriorBall s/s^2) (𝓝[>] 0) (𝓝 (5*sqrt 5/(4*π))) := by
  simp_rw [c5Prior_ball_eq]
  exact c5_ball_limit


#print axioms c5Prior_ball_eq
#print axioms c5_prior_ball_limit
end FractalFisher

