import FractalFisherGlobal

/-! The four local regular C5 phase points give a precise global
two-dimensional sublevel-volume asymptotic on the phase square. -/
noncomputable section
open Real Set Filter MeasureTheory Finset Classical
open scoped Topology ENNReal
namespace FractalFisher

def c5Angle : Fin 4 → ℝ := ![2*π/5,-(2*π/5),4*π/5,-(4*π/5)]
def c5Center (i:Fin 4) : ℂ := ⟨c5Angle i,-c5Angle i⟩
def c5Square : Set ℂ := {z | z.re ∈ Icc (-π) π ∧ z.im ∈ Icc (-π) π}
def c5Distance (z:ℂ) : ℝ := ‖c5Offset 0 0 z‖
def c5Ball (s:ℝ) : ℝ := (volume (globalSublevel c5Square c5Distance s)).toReal/(4*π^2)

lemma c5Square_compact : IsCompact c5Square := by
  have he : c5Square = Complex.equivRealProdCLM.symm ''
      (Icc (-π) π ×ˢ Icc (-π) π) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.re,z.im),hz,by apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]⟩
    · rintro ⟨⟨x,y⟩,hxy,rfl⟩
      simpa [c5Square,Complex.equivRealProdCLM_symm_apply,and_assoc,and_comm,and_left_comm] using hxy
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

lemma c5Distance_cont : Continuous c5Distance := by
  unfold c5Distance
  apply Continuous.norm
  unfold c5Offset
  simp only [zero_add]
  have hc : Continuous (fun z:ℂ => fun j:Fin 5 => sqrt 5*(c5Prob z.re z.im j-1/5)) := by
    apply continuous_pi
    intro j
    unfold c5Prob
    fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp hc

lemma c5Distance_zero (z:ℂ) : c5Distance z=0 ↔ c5Flat z.re z.im := by
  unfold c5Distance
  rw [norm_eq_zero]
  constructor
  · intro h j
    have he:=congrArg (fun p : EuclideanSpace ℝ (Fin 5) => p.ofLp j) h
    change sqrt 5*(c5Prob (0+z.re) (0+z.im) j-1/5)=0 at he
    rw [zero_add,zero_add] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))
  · intro h
    apply WithLp.ofLp_injective
    funext j
    simp [c5Offset,h j]

lemma c5_angle_bound (i:Fin 4) : |c5Angle i| ≤ 4*π/5 := by
  fin_cases i <;> simp [c5Angle,abs_of_pos Real.pi_pos,abs_div,abs_mul] <;>
    linarith [Real.pi_pos]

lemma c5_angle_abs (i:Fin 4) : |c5Angle i|=2*π/5 ∨ |c5Angle i|=4*π/5 := by
  fin_cases i <;> simp [c5Angle,abs_of_pos Real.pi_pos,abs_div,abs_mul]

lemma c5_center_flat (i:Fin 4) :
    c5Flat (c5Angle i) (-c5Angle i) := by
  have hi : |c5Angle i|≤π := (c5_angle_bound i).trans (by linarith [pi_pos])
  apply (c5Flat_classification (abs_le.mp hi) (abs_le.mp (by simpa using hi))).2
  exact ⟨rfl,c5_angle_abs i⟩

lemma c5_zeros (z:ℂ) (hz : z∈c5Square) (h0 : c5Distance z=0) :
    ∃ i:Fin 4, z=c5Center i := by
  obtain ⟨hu,ht|ht⟩ := (c5Flat_classification hz.1 hz.2).1 ((c5Distance_zero z).1 h0)
  · have hp : 0≤2*π/5 := by positivity
    rcases (abs_eq hp).mp ht with h|h
    · exact ⟨0,by apply Complex.ext <;> simp [c5Center,c5Angle,h,hu]⟩
    · exact ⟨1,by apply Complex.ext <;> simp [c5Center,c5Angle,h,hu]⟩
  · have hp : 0≤4*π/5 := by positivity
    rcases (abs_eq hp).mp ht with h|h
    · exact ⟨2,by apply Complex.ext <;> simp [c5Center,c5Angle,h,hu]⟩
    · exact ⟨3,by apply Complex.ext <;> simp [c5Center,c5Angle,h,hu]⟩

lemma c5_center_sub (δ:ℝ) (hδ:δ≤π/20) (i:Fin 4) :
    Metric.closedBall (c5Center i) δ ⊆ c5Square := by
  intro z hz
  have hd : ‖z-c5Center i‖≤δ := by simpa [dist_eq_norm] using hz
  have h1:|z.re-c5Angle i|≤δ := by
    exact (Complex.abs_re_le_norm (z-c5Center i)).trans hd
  have h2:|z.im-(-c5Angle i)|≤δ := by
    exact (Complex.abs_im_le_norm (z-c5Center i)).trans hd
  have h0 := abs_le.mp (c5_angle_bound i)
  obtain ⟨hl1,hu1⟩ := abs_le.mp h1
  obtain ⟨hl2,hu2⟩ := abs_le.mp h2
  exact ⟨⟨by linarith [pi_pos],by linarith [pi_pos]⟩,
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩⟩

lemma c5_center_sep {i j:Fin 4} (hij:i≠j) :
    π/10 < ‖c5Center i-c5Center j‖ := by
  have hh : π/10 < |c5Angle i-c5Angle j| := by
    fin_cases i <;> fin_cases j <;> simp_all [c5Angle] <;>
      first | (rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith [Real.pi_pos])
            | (rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith [Real.pi_pos])
  exact hh.trans_le (Complex.abs_re_le_norm _)

lemma offset_shift (i:Fin 4) (z:ℂ) :
    c5Offset (c5Angle i) (-c5Angle i) z = c5Offset 0 0 (z+c5Center i) := by
  apply WithLp.ofLp_injective
  funext j
  simp [c5Offset,c5Center,add_comm]

lemma shifted_eq_local (i:Fin 4) (δ s:ℝ) :
    shiftedSublevel c5Distance (c5Center i) δ s =
      localBall (c5Offset (c5Angle i) (-c5Angle i)) δ s := by
  ext z
  simp [shiftedSublevel,localBall,c5Distance,offset_shift i z]

theorem c5_global_squeeze {ε:ℝ} (hε:0<ε) (hε₁:ε<1) :
    ∀ᶠ s:ℝ in 𝓝[>] 0,
      (5*sqrt 5/(4*π))/(1+ε)^2 ≤ c5Ball s/s^2 ∧
      c5Ball s/s^2 ≤ (5*sqrt 5/(4*π))/(1-ε)^2 := by
  have hloc (i:Fin 4) :
      ∃ δ>0, δ≤π/20 ∧ ∀ᶠ s:ℝ in 𝓝[>] 0,
        π/(sqrt (c5FisherDet (c5Angle i) (-c5Angle i))*(1+ε)^2) ≤
          (volume (localBall (c5Offset (c5Angle i) (-c5Angle i)) δ s)).toReal/s^2 ∧
        (volume (localBall (c5Offset (c5Angle i) (-c5Angle i)) δ s)).toReal/s^2 ≤
          π/(sqrt (c5FisherDet (c5Angle i) (-c5Angle i))*(1-ε)^2) := by
    have hi : |c5Angle i|≤π := (c5_angle_bound i).trans (by linarith [pi_pos])
    exact c5_local_area_small (abs_le.mp hi) (abs_le.mp (by simpa using hi))
      (c5_center_flat i) hε hε₁ (by positivity)
  choose δ hδ hδρ hb using hloc
  have hpair : ∀ i j:Fin 4, i≠j→δ i+δ j<‖c5Center i-c5Center j‖ := by
    intro i j hij
    exact (show δ i+δ j≤π/10 by linarith [hδρ i,hδρ j]).trans_lt (c5_center_sep hij)
  have hglobal := finite_chart_squeeze c5Square c5Square_compact c5Distance c5Distance_cont
    (fun _=>norm_nonneg _) c5Center δ hδ c5_zeros (fun i=>c5_center_sub _ (hδρ i) i) hpair
  filter_upwards [self_mem_nhdsWithin,hglobal,eventually_all.mpr hb] with s hs hsum hbs
  have hs0 : 0<s := hs
  have h4π : 0 < 4*π^2 := by positivity
  have hsum' : ∑ i:Fin 4, localCoeff5 (c5Angle i) = 5*sqrt 5/(4*π) := by
    simpa [c5Angle,Fin.sum_univ_succ,add_assoc] using c5_four_coeff_sum
  have hf : c5Ball s/s^2 =
      ∑ i:Fin 4, ((volume (localBall (c5Offset (c5Angle i) (-c5Angle i)) (δ i) s)).toReal/s^2)/(4*π^2) := by
    unfold c5Ball
    rw [hsum]
    simp_rw [shifted_eq_local,←Finset.sum_div]
    ring
  rw [hf,←hsum',Finset.sum_div,Finset.sum_div]
  constructor
  · apply sum_le_sum
    intro i _
    have hh := div_le_div_of_nonneg_right (hbs i).1 h4π.le
    convert hh using 1
    unfold localCoeff5
    field_simp [pi_ne_zero,show 1+ε≠0 by positivity]
  · apply sum_le_sum
    intro i _
    have hh := div_le_div_of_nonneg_right (hbs i).2 h4π.le
    convert hh using 1
    unfold localCoeff5
    field_simp [pi_ne_zero,show 1-ε≠0 by linarith]

theorem c5_ball_limit :
    Tendsto (fun s : ℝ => c5Ball s/s^2) (𝓝[>] 0) (𝓝 (5*sqrt 5/(4*π))) := by
  let C := 5*sqrt 5/(4*π)
  have h₁ : Tendsto (fun e:ℝ=>C/(1+e)^2) (𝓝[>] 0) (𝓝 C) := by
    have h : ContinuousAt (fun e:ℝ=>C/(1+e)^2) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun e:ℝ=>C/(1-e)^2) (𝓝[>] 0) (𝓝 C) := by
    have h : ContinuousAt (fun e:ℝ=>C/(1-e)^2) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_order.2
  constructor
  · intro l hl
    have hlt := h₁.eventually (eventually_gt_nhds hl)
    have hlt1 : ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ), e<1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    have hex : ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ), 0<e ∧ e<1 ∧ l<C/(1+e)^2 := by
      filter_upwards [self_mem_nhdsWithin,hlt1,hlt] with e he he1 hel
      exact ⟨he,he1,hel⟩
    obtain ⟨e,he,he1,hel⟩ := hex.exists
    exact (c5_global_squeeze he he1).mono (fun s hs=>hel.trans_le hs.1)
  · intro u hu
    have hlt := h₂.eventually (eventually_lt_nhds hu)
    have hlt1 : ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ), e<1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    have hex : ∀ᶠ e:ℝ in 𝓝[>] (0:ℝ), 0<e ∧ e<1 ∧ C/(1-e)^2<u := by
      filter_upwards [self_mem_nhdsWithin,hlt1,hlt] with e he he1 hel
      exact ⟨he,he1,hel⟩
    obtain ⟨e,he,he1,hel⟩ := hex.exists
    exact (c5_global_squeeze he he1).mono (fun s hs=>hs.2.trans_lt hel)

#print axioms c5_global_squeeze
#print axioms c5_ball_limit
end FractalFisher
