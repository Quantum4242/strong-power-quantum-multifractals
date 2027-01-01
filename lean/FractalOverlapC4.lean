import FractalOverlapPowerBall
import FractalFisherLatent
import FractalMarginal
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-! The probability vector law on the actual physical four-cycle rows
is connected to the sharp overlap endpoint. A null-set sanitization
permits the all-input validity hypotheses in the finite product theorem. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalEmpirical FractalMixture FractalFisher

def uniform4 : Fin 4→ℝ := fun _=>1/4

lemma uniform4_pos (v:Fin 4):0<uniform4 v:=by norm_num [uniform4]
lemma uniform4_sum:∑ v,uniform4 v=1:=by norm_num [uniform4,Fin.sum_univ_succ]

def validLaw : Set (Fin 4→ℝ) := {p | (∀ v,0≤p v) ∧ ∑ v,p v=1}

lemma valid_measurable : MeasurableSet validLaw := by
  have h : validLaw = (⋂ i:Fin 4,{p:Fin 4→ℝ|0≤p i})∩{p|∑ v,p v=1}:=by ext p; simp [validLaw]
  rw [h]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter (fun i=>measurableSet_le measurable_const (measurable_pi_apply i))
  · exact (Finset.measurable_sum _ (fun i _=>measurable_pi_apply i)) (measurableSet_singleton (1:ℝ))

lemma component_ae_valid (d:Fin 4) : ∀ᵐ p ∂componentPrior d, p∈validLaw := by
  rw [componentPrior]
  exact (ae_map_iff (latent_measurable d).aemeasurable (p:=fun p=>p∈validLaw) valid_measurable).2 (Eventually.of_forall fun z=>⟨FractalLatent.latent_nonneg d z,FractalLatent.latent_sum d z⟩)

lemma full_ae_valid (d:Fin 4) : ∀ᵐ p ∂fullPrior d,p∈validLaw := by
  rw [fullPrior]
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  exact ⟨component_ae_valid d,component_ae_valid (FractalSwitch.move false d)⟩

def sanitize (p:Fin 4→ℝ) : Fin 4→ℝ := if p∈validLaw then p else uniform4

lemma sanitize_valid (p:Fin 4→ℝ) : sanitize p∈validLaw := by
  by_cases h:p∈validLaw
  · simp [sanitize,h]
  · rw [sanitize,if_neg h]
    exact And.intro (fun v=>(uniform4_pos v).le) uniform4_sum

lemma sanitize_measurable (v:Fin 4) : Measurable (fun p:Fin 4→ℝ=>sanitize p v) := by
  have he : (fun p:Fin 4→ℝ=>sanitize p v)=validLaw.piecewise (fun p=>p v) (fun _=>uniform4 v):=by
    funext p; by_cases h:p∈validLaw <;> simp [sanitize,Set.piecewise,h]
  rw [he]
  exact (measurable_pi_apply v).piecewise valid_measurable measurable_const

lemma sanitize_ae (d:Fin 4) : ∀ᵐ p ∂fullPrior d,sanitize p=p := by
  filter_upwards [full_ae_valid d] with p hp
  simp [sanitize,hp]

lemma fisher4_eq (p:Fin 4→ℝ) :
    FractalOverlap.fisher uniform4 p uniform4=FractalFisher.fisher p := by
  unfold FractalOverlap.fisher euNorm euSq delta FractalFisher.fisher FractalFisher.fisherSq
  congr 1
  apply sum_congr rfl
  intro v _
  norm_num [uniform4,div_pow,Real.sq_sqrt]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤4)]
  ring

lemma prior_open_eq (d:Fin 4) (s:ℝ) :
    priorMass (fullPrior d) sanitize uniform4 s =
      (fullPrior d {p|FractalFisher.fisher p<s}).toReal := by
  unfold priorMass priorBall Measure.real
  congr 1
  apply measure_congr
  filter_upwards [sanitize_ae d] with p hp
  simp [hp,fisher4_eq]

lemma actual_overlap_eq (d:Fin 4) (n:ℕ) :
    overlap (K:=Fin (n+2)) (fullPrior d) sanitize uniform4 =
      ∑ w:Fin (n+2)→Fin 4,min (FractalSwitch.P (fun _=>d) w) (prob uniform4 w) := by
  have h (w:Fin (n+2)→Fin 4):
      mixture (fullPrior d) sanitize w=FractalSwitch.P (fun _=>d) w := by
    unfold mixture
    rw [actual_position_prior]
    apply integral_congr_ae
    filter_upwards [sanitize_ae d] with p hp
    simp [hp,wordProb,prob]
  unfold overlap
  simp_rw [h]
  congr 2 <;> exact Subsingleton.elim _ _

def closedConst : ℝ := 2/(Real.pi*Real.sqrt (Real.sqrt 3))
lemma closedConst_pos:0<closedConst:=by unfold closedConst; positivity

lemma open_ball_power_limit (d:Fin 4) :
    Tendsto (fun s=>priorMass (fullPrior d) sanitize uniform4 s/Real.sqrt s)
      (𝓝[>] 0) (𝓝 closedConst) := by
  have hclosed:=actual_prior_ball_limit d
  change Tendsto (fun s=>fullBall d s/Real.sqrt s) (𝓝[>] 0) (𝓝 closedConst) at hclosed
  have hpos:∀ᶠ s:ℝ in 𝓝[>] 0,0<s:=self_mem_nhdsWithin
  have hup : ∀ᶠ s:ℝ in 𝓝[>] 0, priorMass (fullPrior d) sanitize uniform4 s/Real.sqrt s≤
        fullBall d s/Real.sqrt s := by
    filter_upwards [hpos] with s hs
    rw [prior_open_eq]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    unfold fullBall
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun p hp=>show FractalFisher.fisher p≤s from le_of_lt hp))
  apply tendsto_order.2
  constructor
  · intro b hb
    have hc : ∃ a:ℝ,0<a ∧ a<1 ∧ b<closedConst*Real.sqrt a := by
      have ht : Tendsto (fun a:ℝ=>closedConst*Real.sqrt a) (𝓝[<] 1) (𝓝 closedConst) := by
        have h:Continuous (fun a:ℝ=>closedConst*Real.sqrt a):=continuous_const.mul Real.continuous_sqrt
        simpa using (h.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1) (a:=(1:ℝ)))
      have hp:∀ᶠ a:ℝ in 𝓝[<] 1,0<a:=mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds zero_lt_one)
      have ha:∀ᶠ a:ℝ in 𝓝[<] 1,a<1:=self_mem_nhdsWithin
      have hh:∀ᶠ a:ℝ in 𝓝[<] 1,0<a ∧ a<1 ∧ b<closedConst*Real.sqrt a := by
        filter_upwards [hp,ha,ht.eventually (eventually_gt_nhds hb)] with a h₁ h₂ h₃; exact ⟨h₁,h₂,h₃⟩
      exact hh.exists
    obtain ⟨a,ha,ha',hb'⟩:=hc
    have hs : Tendsto (fun s:ℝ=>a*s) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      constructor
      · have h:Continuous (fun s:ℝ=>a*s):=continuous_const.mul continuous_id
        simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0) (a:=(0:ℝ)))
      · filter_upwards [hpos] with s hs; exact mul_pos ha hs
    have hscaled := (hclosed.comp hs).mul_const (Real.sqrt a)
    filter_upwards [hpos,hscaled.eventually (eventually_gt_nhds hb')] with s hs hs'
    have hineq : fullBall d (a*s)≤priorMass (fullPrior d) sanitize uniform4 s := by
      rw [prior_open_eq]
      unfold fullBall
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun p hp=>
        lt_of_le_of_lt (show FractalFisher.fisher p≤a*s from hp) (by nlinarith [mul_lt_mul_of_pos_right ha' hs])))
    have hEq : fullBall d (a*s)/Real.sqrt (a*s)*Real.sqrt a=fullBall d (a*s)/Real.sqrt s := by
      rw [Real.sqrt_mul ha.le]
      have h1:Real.sqrt a≠0:=ne_of_gt (Real.sqrt_pos.2 ha)
      have h2:Real.sqrt s≠0:=ne_of_gt (Real.sqrt_pos.2 hs)
      field_simp
    change b<fullBall d (a*s)/Real.sqrt (a*s)*Real.sqrt a at hs'
    rw [hEq] at hs'
    exact hs'.trans_le (div_le_div_of_nonneg_right hineq (Real.sqrt_nonneg _))
  · intro b hb
    filter_upwards [hup,hclosed.eventually (eventually_lt_nhds hb)] with s hs hs'
    exact hs.trans_lt hs'

#print axioms actual_overlap_eq
#print axioms open_ball_power_limit
end FractalOverlap
