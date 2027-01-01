import FractalFiniteInfoTiming

/-! Exact implication from the moving product-gap distribution to the
actual finite-observation mean purity. The timing density is fixed but
arbitrary absolutely continuous; the proof needs no Fourier-decay rate.
The only input still to supply from the four-variable CLT is the
convergence of the threshold event probabilities. -/
noncomputable section
open Classical Finset MeasureTheory Filter
open scoped Topology
namespace FractalFiniteInfo
open FractalCesaro FractalPurity

section ThresholdConvergence
variable {X:Type*} [Fintype X]
lemma shell_le_difference (w g:X→ℝ) (u v:ℝ) (hw:∀ x,0≤w x) (huv:u<v) :
    lawMass w (fun x=>u < |g x| ∧ |g x| < v) ≤
    lawMass w (fun x=>|g x|≤v)-lawMass w (fun x=>|g x|≤u) := by
  unfold lawMass
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases hu:|g i|≤u
  · have hv:|g i|≤v := hu.trans huv.le
    simp [hu,hv,not_lt_of_ge]
  · by_cases hv:|g i|<v
    · have hv':|g i|≤v := hv.le
      simp [hu,hv,hv',lt_of_not_ge hu]
    · by_cases hv':|g i|≤v <;> simp [hu,hv,hv',hw]

/-- Uniform bounds near zero and at infinity imply that the characteristic
average tends to p whenever every fixed positive absolute-gap threshold
has probability tending to p. Thus a growing spread of actual gap
magnitudes, rather than pointwise CLT convergence of matrix entries,
controls the mean purity. -/
theorem kernel_profile {X:ℕ→Type*} [∀ n,Fintype (X n)]
    (w g:(n:ℕ)→X n→ℝ) (p:ℝ) (K:ℝ→ℂ)
    (hw:∀ n i,0≤w n i) (hs:∀ n,∑ i,w n i=1)
    (hbound:∀ x,‖K x‖≤1)
    (hsmall:∀ ε:ℝ,0<ε→∃ u:ℝ,0<u ∧ ∀ x,|x|≤u→‖K x-1‖≤ε)
    (hlarge:∀ ε:ℝ,0<ε→∃ v:ℝ,0<v ∧ ∀ x,v≤|x|→‖K x‖≤ε)
    (hCDF:∀ u:ℝ,0<u→Tendsto (fun n=>lawMass (w n) (fun i=>|g n i|≤u)) atTop (𝓝 p)) :
    Tendsto (fun n=>∑ i,(w n i:ℂ)*K (g n i)) atTop (𝓝 (p:ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u,hu,hK1⟩:=hsmall (ε/4) (by positivity)
  obtain ⟨v,hv,hK2⟩:=hlarge (ε/4) (by positivity)
  let c:=min u (v/2)
  have hc:0<c:=lt_min hu (by positivity)
  have hcv:c<v:=(min_le_right _ _).trans_lt (by linarith)
  have hcCDF:=hCDF c hc
  have hvCDF:=hCDF v hv
  have hdiff := hvCDF.sub hcCDF
  rw [sub_self] at hdiff
  have hnear := Metric.tendsto_nhds.mp hcCDF (ε/4) (by positivity)
  have hfar := Metric.tendsto_nhds.mp hdiff (ε/4) (by positivity)
  filter_upwards [hnear,hfar] with n hn hfn
  have hkernel:=threshold_kernel (w n) (g n) K c v (ε/4) (ε/4)
    (hw n) (hs n) hcv (by positivity) (by positivity) hbound
    (fun i hi=>hK1 _ (hi.trans (min_le_left _ _))) (fun i hi=>hK2 _ hi)
  have hshell:=shell_le_difference (w n) (g n) c v (hw n) hcv
  rw [Real.dist_eq] at hn
  simp only [Real.dist_eq,sub_zero] at hfn
  rw [max_self] at hkernel
  let s:= lawMass (w n) (fun i=>|g n i|≤c)
  rw [dist_eq_norm]
  calc
    _≤‖(∑ i,(w n i:ℂ)*K (g n i))-(s:ℂ)‖+‖(s:ℂ)-(p:ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤ε/4+(lawMass (w n) (fun i=>|g n i|≤v)-s)+|s-p| := by
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      linarith
    _<ε := by
      change |s-p| < ε/4 at hn
      change |lawMass (w n) (fun i=>|g n i|≤v)-s|<ε/4 at hfn
      linarith [le_abs_self (lawMass (w n) (fun i=>|g n i|≤v)-s)]

end ThresholdConvergence

theorem observedPurity_profile {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,Fintype (R n)]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (T:ℕ→ℝ) (p:ℝ)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1)
    (hb:∀ n,∑ i,Complex.normSq (b n i)=1)
    (hCDF:∀ u:ℝ,0<u→Tendsto
      (fun n=>lawMass (qMass (a n) (b n)) (fun i=>|T n*qGap (E n) (F n) i|≤u)) atTop (𝓝 p)) :
    Tendsto (fun n=>observedPurity ν (E n) (F n) (a n) (b n) (T n)) atTop (𝓝 (p:ℂ)) := by
  simp_rw [observedPurity_quad]
  exact kernel_profile (fun n=>qMass (a n) (b n))
    (fun n i=>T n*qGap (E n) (F n) i) p (timingChar ν)
    (fun n=>qMass_nonneg _ _) (fun n=>qMass_sum _ _ (ha n) (hb n))
    (timingChar_norm_le ν) (timingChar_small ν) (timingChar_large ν hac) hCDF

#print axioms shell_le_difference
#print axioms kernel_profile
#print axioms observedPurity_profile
end FractalFiniteInfo
