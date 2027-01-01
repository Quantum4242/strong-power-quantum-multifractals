import FractalFiniteInfoBlockProfile
import FractalTimeCLT
import FractalIIDMoments
import FractalPhysical

/-! Connect the one-dimensional finite iid word CLT to the normalized
log-magnitude law of arbitrary macroscopic subblocks. This is the
remaining probabilistic input in observedPurity_block_profile. -/
noncomputable section
open Classical Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace FractalFiniteInfo
open FractalTimeCLT FractalEmpirical FractalPhysical
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def diracProb (x:ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x,inferInstance⟩

lemma continuous_diracProb : Continuous diracProb := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_lintegral]
  intro f
  have h : (fun x:ℝ=>∫⁻ ω:ℝ, (f ω:ℝ≥0∞) ∂(diracProb x:Measure ℝ)) =
      fun x=> (f x:ℝ≥0∞) := by
    funext x
    exact lintegral_dirac' _ (by fun_prop)
  rw [h]
  exact ENNReal.continuous_coe.comp f.continuous

def scaledProb (μ:ProbabilityMeasure ℝ) (c:ℝ) : ProbabilityMeasure ℝ :=
  μ.map (fun x=>c*x)

lemma scaledProb_prod (μ:ProbabilityMeasure ℝ) (c:ℝ) :
    scaledProb μ c=(μ.prod (diracProb c)).map (fun p:ℝ×ℝ=>p.2*p.1) := by
  apply Subtype.ext
  simp only [scaledProb,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change (μ:Measure ℝ).map _ = ((μ:Measure ℝ).prod (Measure.dirac c)).map _
  rw [Measure.prod_dirac,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem scaledProb_convergence (μs:ℕ→ProbabilityMeasure ℝ) (μ:ProbabilityMeasure ℝ)
    (cs:ℕ→ℝ) (c:ℝ) (hμ:Tendsto μs atTop (𝓝 μ)) (hc:Tendsto cs atTop (𝓝 c)) :
    Tendsto (fun n=>scaledProb (μs n) (cs n)) atTop (𝓝 (scaledProb μ c)) := by
  simp only [scaledProb_prod]
  have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hμ.prodMk_nhds (continuous_diracProb.continuousAt.tendsto.comp hc))
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod (by fun_prop)

lemma scaledProb_atomic {V:Type*} [Fintype V]
    (w f:V→ℝ) (hw:∀ i,0≤w i) (hs:∑ i,w i=1) (c:ℝ) :
    scaledProb (specProb w f hw hs) c =
      specProb w (fun i=>c*f i) hw hs := by
  apply Subtype.ext
  change (atomMeasure w f).map (fun x=>c*x)=atomMeasure w (fun i=>c*f i)
  exact atomMeasure_map w f _ (by fun_prop)

def stdGauss : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

lemma scaledGauss_atomless (c:ℝ) (hc:c≠0) :
    NullSingletonClass (scaledProb stdGauss c:Measure ℝ) := by
  apply NullSingletonClass.mk
  intro x
  unfold scaledProb stdGauss
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have he:(fun y:ℝ=>c*y) ⁻¹' {x} = {x/c} := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    rw [eq_div_iff hc,mul_comm]
  rw [he]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)

variable {V:Type*} [Fintype V] [DecidableEq V]

/-- Scalar CLT with a variable positive depth and asymptotic cut factor.
The limiting distribution is a scaled standard normal, with a fully
certified finite atomic law. -/
theorem subblock_CLT (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (h0:∑ i,p i*f i=0) (h1:∑ i,p i*(f i)^2=1)
    (depth:ℕ→ℕ) (cs:ℕ→ℝ) (c:ℝ)
    (hdepth:Tendsto depth atTop atTop) (hc:Tendsto cs atTop (𝓝 c)) :
    Tendsto (fun n=>specProb (prob (K:=Fin (depth n)) p)
      (fun w=>cs n*standardizedSum f (depth n) w)
      (fun _=>prob_nonneg p hp _)
      (by unfold prob; rw [←Fintype.prod_sum (fun (_:Fin (depth n)) i=>p i)]; simp [hs]))
        atTop (𝓝 (scaledProb stdGauss c)) := by
  have hclt: Tendsto (fun n=>wordProb p f hp hs (depth n)) atTop (𝓝 stdGauss) :=
    (wordProb_CLT p f hp hs h0 h1).comp hdepth
  have h:=scaledProb_convergence _ _ cs c hclt hc
  refine h.congr fun n=>?_
  rw [show wordProb p f hp hs (depth n) =
      specProb (prob (K:=Fin (depth n)) p) (standardizedSum f (depth n))
        (fun _=>prob_nonneg p hp _)
        (by unfold prob; rw [←Fintype.prod_sum (fun (_:Fin (depth n)) i=>p i)]; simp [hs]) by rfl]
  rw [scaledProb_atomic]

/-- Product energies have exactly additive negative log magnitudes; the
block law's centered and scaled argument equals the scaled finite iid sum. -/
lemma energy_logMagnitude (E:V→ℝ) (hE:∀ i,E i≠0) (k:ℕ) (w:Fin k→V) :
    logMagnitude (energy E w)=∑ i,logMagnitude (E (w i)) := by
  unfold logMagnitude energy
  rw [abs_prod,Real.log_prod (fun i _=>abs_ne_zero.mpr (hE _)),←sum_neg_distrib]

lemma normLog_word (E:V→ℝ) (hE:∀ i,E i≠0) (m s scale:ℝ)
    (hs:s≠0) (hscale:scale≠0) (k:ℕ) (w:Fin k→V) :
    normLog (energy E) (k*m) scale w =
      (s*Real.sqrt k/scale)*standardizedSum (fun i=>(logMagnitude (E i)-m)/s) k w := by
  by_cases hk:k=0
  · subst k
    simp [normLog,energy_logMagnitude E hE,standardizedSum]
  unfold normLog standardizedSum
  rw [energy_logMagnitude E hE]
  rw [←Finset.sum_div,sum_sub_distrib,sum_const]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hsq:Real.sqrt (k:ℝ)≠0 := by positivity
  field_simp <;> ring

#print axioms continuous_diracProb
#print axioms scaledProb_convergence
#print axioms scaledGauss_atomless
#print axioms subblock_CLT
#print axioms normLog_word
end FractalFiniteInfo
