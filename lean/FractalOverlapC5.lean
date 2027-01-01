import FractalOverlapPowerConstant
import FractalFisherC5Semantics
set_option maxHeartbeats 300000
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
namespace FractalOverlap
open FractalEmpirical FractalMixture FractalFisher

def uniform5 : Fin 5→ℝ := fun _=>1/5
lemma uniform5_pos (v:Fin 5):0<uniform5 v:=by norm_num [uniform5]
lemma uniform5_sum:∑ v,uniform5 v=1:=by norm_num [uniform5,Fin.sum_univ_succ]

lemma latent5_measurable (v:Fin 5):Measurable (fun z=>c5Latent z v):=
  (continuous_apply v).measurable.comp c5Latent_cont.measurable

lemma fisher5_eq (p:Fin 5→ℝ) : FractalOverlap.fisher uniform5 p uniform5 = c5Fisher p := by
  unfold FractalOverlap.fisher euNorm euSq delta c5Fisher
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply sum_congr rfl
  intro v _
  simp only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp, uniform5]
  norm_num [div_pow]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num:(0:ℝ)≤5)]
  ring

lemma c5_open_mass (s:ℝ):priorMass c5Haar c5Latent uniform5 s =
    (c5Prior {p|c5Fisher p<s}).toReal :=by
  unfold priorMass priorBall Measure.real c5Prior
  rw [Measure.map_apply c5Latent_cont.measurable (measurableSet_lt c5Fisher_cont.measurable measurable_const)]
  apply congrArg ENNReal.toReal
  apply congrArg (c5Haar)
  ext z
  simp [fisher5_eq]

lemma c5_open_limit : Tendsto (fun s=>priorMass c5Haar c5Latent uniform5 s/s^2)
    (𝓝[>] 0) (𝓝 (5*Real.sqrt 5/(4*Real.pi))) := by
  let C:=5*Real.sqrt 5/(4*Real.pi)
  have hC:0<C:=by dsimp [C]; positivity
  have hclosed:=c5_prior_ball_limit
  have hpos:∀ᶠ s:ℝ in 𝓝[>] 0,0<s:=self_mem_nhdsWithin
  letI := c5Haar_prob
  have hup:∀ᶠ s:ℝ in 𝓝[>] 0,priorMass c5Haar c5Latent uniform5 s/s^2≤c5PriorBall s/s^2:=by
    filter_upwards [hpos] with s _
    rw [c5_open_mass]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    unfold c5PriorBall
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun p hp=>show c5Fisher p≤s from le_of_lt hp))
  apply tendsto_order.2
  constructor
  · intro b hb
    have hc:∃ a:ℝ,0<a ∧ a<1 ∧ b<C*a^2:=by
      have ht:Tendsto (fun a:ℝ=>C*a^2) (𝓝[<] 1) (𝓝 C):=by
        have h:Continuous (fun a:ℝ=>C*a^2):=continuous_const.mul (continuous_id.pow 2)
        simpa using (h.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1) (a:=(1:ℝ)))
      have hp:∀ᶠ a:ℝ in 𝓝[<] 1,0<a:=mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds zero_lt_one)
      have ha:∀ᶠ a:ℝ in 𝓝[<] 1,a<1:=self_mem_nhdsWithin
      have hh:∀ᶠ a:ℝ in 𝓝[<] 1,0<a ∧ a<1 ∧ b<C*a^2:=by
        filter_upwards [hp,ha,ht.eventually (eventually_gt_nhds hb)] with a h1 h2 h3; exact ⟨h1,h2,h3⟩
      exact hh.exists
    obtain ⟨a,ha,ha',hb'⟩:=hc
    have hs:Tendsto (fun s:ℝ=>a*s) (𝓝[>] 0) (𝓝[>] 0):=by
      apply tendsto_nhdsWithin_iff.2
      constructor
      · have h:Continuous (fun s:ℝ=>a*s):=continuous_const.mul continuous_id
        simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0) (a:=(0:ℝ)))
      · filter_upwards [hpos] with s hs; exact mul_pos ha hs
    have hscaled:=(hclosed.comp hs).mul_const (a^2)
    filter_upwards [hpos,hscaled.eventually (eventually_gt_nhds hb')] with s hs hs'
    have hineq:c5PriorBall (a*s)≤priorMass c5Haar c5Latent uniform5 s:=by
      rw [c5_open_mass]
      unfold c5PriorBall
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun p hp=>
        lt_of_le_of_lt (show c5Fisher p≤a*s from hp) (by nlinarith [mul_lt_mul_of_pos_right ha' hs])))
    have he:c5PriorBall (a*s)/(a*s)^2*a^2=c5PriorBall (a*s)/s^2:=by
      field_simp [ha.ne',hs.ne']
    change b<c5PriorBall (a*s)/(a*s)^2*a^2 at hs'
    rw [he] at hs'
    exact hs'.trans_le (div_le_div_of_nonneg_right hineq (sq_nonneg _))
  · intro b hb
    filter_upwards [hup,hclosed.eventually (eventually_lt_nhds hb)] with s hs hs'
    exact hs.trans_lt hs'

lemma latent5_mixture_eq (n:ℕ) (w:Fin (n+2)→Fin 5) :
    mixture c5Haar c5Latent w=(FractalPhysical.dephased c5Eigen c5Basis (fun _=>0) w).re:=by
  rw [c5_prior_formula]
  simp only [Complex.ofReal_re]
  unfold mixture c5Prior
  have hm : Measurable (c5Word w):=by unfold c5Word; fun_prop
  rw [integral_map c5Latent_cont.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem actual_C5_sharp_overlap :
    Tendsto (fun n => (∑ w:Fin (n+2)→Fin 5,min
      (FractalPhysical.dephased c5Eigen c5Basis (fun _=>0) w).re (prob uniform5 w)) /
      (Real.log (nreal n)/nreal n)) atTop (𝓝 (5*Real.sqrt 5/(2*Real.pi))) := by
  letI := c5Haar_prob
  have hpow:Tendsto (fun s=>priorMass c5Haar c5Latent uniform5 s/s^(2:ℝ))
      (𝓝[>] 0) (𝓝 (5*Real.sqrt 5/(4*Real.pi))):=by
    simpa only [Real.rpow_two] using c5_open_limit
  have h:=overlap_power_constant c5Haar c5Latent latent5_measurable c5Latent_nonneg c5Latent_sum
    uniform5 uniform5_pos uniform5_sum 2 (5*Real.sqrt 5/(4*Real.pi)) (by norm_num) (by positivity) hpow
  have hc:(5*Real.sqrt 5/(4*Real.pi))*(Real.sqrt 2)^(2:ℝ)=5*Real.sqrt 5/(2*Real.pi):=by
    rw [Real.rpow_two,Real.sq_sqrt (by norm_num: (0:ℝ)≤2)]
    ring
  rw [hc] at h
  apply h.congr
  intro n
  rw [Real.rpow_two,radius_sq]
  unfold overlap
  simp_rw [latent5_mixture_eq]
  apply congrArg (fun x:ℝ=>x/(Real.log (nreal n)/nreal n))
  apply Finset.sum_congr
  · exact Finset.ext (fun w=>by simp only [Finset.mem_univ])
  · intro w hw; rfl
#print axioms fisher5_eq
#print axioms c5_open_limit
#print axioms actual_C5_sharp_overlap
end FractalOverlap
