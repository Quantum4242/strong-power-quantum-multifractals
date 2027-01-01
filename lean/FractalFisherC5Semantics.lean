import FractalFisherC5Actual

/-! The phase law is an actual probability law supported on the simplex,
and the shifted matrix is exactly the loopless ordinary cycle adjacency
plus the identity. -/
noncomputable section
open Real Finset Classical MeasureTheory Filter
open scoped MeasureTheory Topology BigOperators ENNReal
namespace FractalFisher

def c5Graph : SimpleGraph (Fin 5) where
  Adj i j := i-j=1 ∨ j-i=1
  symm := by constructor; intro i j h; exact h.symm
  loopless := by constructor; intro i h; simpa using h

instance : DecidableRel c5Graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma c5Shift_eq : c5Shift=1+c5Graph.adjMatrix ℂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c5Shift,SimpleGraph.adjMatrix,c5Graph,Matrix.one_apply,Matrix.add_apply,
      Fin.sub_def,Fin.ext_iff]

lemma c5Latent_nonneg (z:Circle×Circle) (j:Fin 5) : 0≤c5Latent z j := Complex.normSq_nonneg _
lemma c5Latent_sum (z:Circle×Circle) : ∑ j,c5Latent z j=1 := by
  obtain ⟨t,ht⟩ := Circle.exp_surjective z.1
  obtain ⟨u,hu⟩ := Circle.exp_surjective z.2
  have h:(Circle.exp t,Circle.exp u)=z := Prod.ext ht hu
  rw [←h]
  have he := c5Latent_angle (t,u)
  change c5Latent (Circle.exp t,Circle.exp u)=c5Prob t u at he
  rw [he]
  exact c5Prob_sum t u

instance : IsProbabilityMeasure c5Prior := by
  letI := c5Haar_prob
  constructor
  rw [c5Prior,Measure.map_apply c5Latent_cont.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem c5_prior_simplex :
    ∀ᵐ p ∂c5Prior, (∀ j,0≤p j) ∧ ∑ j,p j=1 := by
  unfold c5Prior
  rw [ae_map_iff c5Latent_cont.measurable.aemeasurable]
  · exact Filter.Eventually.of_forall (fun z=>⟨c5Latent_nonneg z,c5Latent_sum z⟩)
  · change MeasurableSet ({p : Fin 5→ℝ | ∀ j,0≤p j} ∩ {p|∑ j,p j=1})
    apply MeasurableSet.inter
    · rw [show {p : Fin 5→ℝ | ∀ j,0≤p j}= ⋂ j, {p : Fin 5→ℝ | 0≤p j} from by ext p; simp]
      exact MeasurableSet.iInter fun j=>measurableSet_le measurable_const (measurable_pi_apply j)
    · exact measurableSet_eq_fun (by fun_prop) measurable_const

variable {K:Type*} [Fintype K]

theorem c5_ordinary_actual_prior (y:K→Fin 5) :
    Tendsto (fun T:ℝ => FractalCesaro.avg (fun t =>
      (Complex.normSq (CyclePilotMatrix.evolution
        ((FractalPhysical.strongGraph (K:=K) c5Graph).adjMatrix ℂ) t
        (fun _=>0) y):ℂ)) T) atTop
      (𝓝 ((∫ p,c5Word y p ∂c5Prior:ℝ):ℂ)) := by
  rw [FractalPhysical.strongGraph_adj,←c5Shift_eq]
  exact c5_actual_prior y

#print axioms c5Shift_eq
#print axioms c5_prior_simplex
#print axioms c5_ordinary_actual_prior
end FractalFisher
