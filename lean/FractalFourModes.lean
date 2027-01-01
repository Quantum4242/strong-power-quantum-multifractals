import FractalClockSeparation

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Topology
namespace FractalSwitch
variable {n : ℕ}

def target (n : ℕ) : Word n → Word n → ℝ := fun _ _ => flat n
def pointSet (d : Fin n → Bool) := Set.range (quantum d)
def average (d : Fin n → Bool) (μ : Measure ℝ) (x y : Word n) :=
  ∫ t, quantum d t x y ∂μ
def lawSet (d : Fin n → Bool) : Set (Word n → Word n → ℝ) :=
  {P | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ P = average d μ}

lemma point_subset (d : Fin n → Bool) : pointSet d ⊆ lawSet d := by
  rintro _ ⟨t,rfl⟩
  refine ⟨Measure.dirac t,inferInstance,?_⟩
  funext x y
  simp [average]

lemma flat_value (n : ℕ) : flat n = (Fintype.card (Word n) : ℝ)⁻¹ := by
  simp [flat,Word]

lemma force_ae (j : Fin n) (d : Fin n → Bool) (hd : d j = false)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (he : average d μ = target n) :
    ∀ᵐ t ∂μ, Clock t := by
  have hi (y : Word n) : Integrable (fun t => flip (y j) * quantum d t 0 y) μ :=
    (prob_integrable μ d 0 y).const_mul _
  have hb : Integrable (bias j d) μ := integrable_finsetSum _ (fun y _ => hi y)
  have hz : ∫ t, bias j d t ∂μ = 0 := by
    unfold bias
    rw [integral_finsetSum _ (fun y _ => hi y)]
    simp_rw [integral_const_mul]
    change (∑ y, flip (y j)*average d μ 0 y) = 0
    rw [he]
    exact target_bias j _
  have hnon : 0 ≤ bias j d := fun t => le_trans (by positivity) (forced j d hd t)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnon hb).mp hz] with t ht
  rw [clock_cos]
  by_contra h
  exact (not_lt.mpr ((forced j d hd t).trans_eq ht)) (by positivity)

theorem plus_law_iff (hn : 0 < n) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    average (plus n) μ = target n ↔ ∀ᵐ t ∂μ, ∃ k : ℤ, t = (2*k+1)*π/4 := by
  simp_rw [← clock_times]
  constructor
  · exact force_ae ⟨0,hn⟩ _ rfl _
  intro h
  funext x y
  exact integral_eq_const (h.mono fun _ ht => plus_flat ht x y)

theorem plus_time_iff (hn : 0 < n) (t : ℝ) :
    quantum (plus n) t = target n ↔ ∃ k : ℤ, t = (2*k+1)*π/4 := by
  have he : average (plus n) (Measure.dirac t) = quantum (plus n) t := by
    funext x y; simp [average]
  simpa only [he,ae_dirac_eq,Filter.eventually_pure] using plus_law_iff hn (Measure.dirac t)

theorem plus_modes (hn : 0 < n) :
    target n ∈ pointSet (plus n) ∧ target n ∈ closure (pointSet (plus n)) ∧
    target n ∈ lawSet (plus n) ∧ target n ∈ closure (lawSet (plus n)) := by
  have h : target n ∈ pointSet (plus n) :=
    ⟨π/4,(plus_time_iff hn _).mpr ⟨0,by norm_num⟩⟩
  have h' := point_subset _ h
  exact ⟨h,subset_closure h,h',subset_closure h'⟩

lemma law_score (j : Fin n) (d : Fin n → Bool) (A ε : ℝ)
    (he : ∀ t, ε ≤ score j A (quantum d t)) (P : Word n → Word n → ℝ)
    (hp : P ∈ lawSet d) : ε ≤ score j A P := by
  obtain ⟨μ,hμ,rfl⟩ := hp
  have hi (y : Word n) : Integrable (fun t => flip (y j) * quantum d t 0 y) μ :=
    (prob_integrable μ d 0 y).const_mul _
  have hb : Integrable (fun t => ∑ y, flip (y j)*quantum d t 0 y) μ := integrable_finsetSum _ (fun y _ => hi y)
  have hr : Integrable (fun t => quantum d t 0 0 - flat n) μ := (prob_integrable μ d 0 0).sub (integrable_const (flat n))
  have h1 := hb.const_mul A
  have h2 := hr.const_mul (orientation n)
  have h : ε ≤ ∫ t, score j A (quantum d t) ∂μ := by
    simpa [score] using! integral_mono (integrable_const (μ:=μ) ε) (h1.add h2)
      (show (fun _ => ε) ≤ (fun t => score j A (quantum d t)) from he)
  unfold score at *
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,integral_sub (prob_integrable μ d 0 0)
    (integrable_const _),integral_finsetSum _ (fun y _ => hi y)] at h
  simpa [integral_const_mul,average] using h

theorem minus_modes (hn : 0 < n) :
    target (n+1) ∉ pointSet (minus n) ∧ target (n+1) ∉ closure (pointSet (minus n)) ∧
    target (n+1) ∉ lawSet (minus n) ∧ target (n+1) ∉ closure (lawSet (minus n)) := by
  let j : Fin (n+1) := ⟨1,by omega⟩
  obtain ⟨A,ε,hε,he⟩ := odd_separator j (by simp [j,Fin.ext_iff])
  have hclosed : IsClosed {P | ε ≤ score j A P} := by
    apply isClosed_le continuous_const
    unfold score
    fun_prop
  have h : target (n+1) ∉ closure (lawSet (minus n)) := by
    intro ht
    have hle : ε ≤ score j A (target (n+1)) :=
      closure_minimal (fun P hp => law_score j _ A ε he P hp) hclosed ht
    simp [score,target,target_bias] at hle
    exact hε.not_ge hle
  have hp : target (n+1) ∉ closure (pointSet (minus n)) :=
    fun hx => h (closure_mono (point_subset _) hx)
  exact ⟨fun hx => hp (subset_closure hx),hp,fun hx => h (subset_closure hx),h⟩

#print axioms force_ae
#print axioms plus_law_iff
#print axioms plus_time_iff
#print axioms plus_modes
#print axioms law_score
#print axioms minus_modes
end FractalSwitch
