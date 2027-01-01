import FractalLatentCircle
import FractalSwitchLocalTransfer
import FractalShannon

/-! Local probability exponent of an actual C4 Cesàro word whose
empirical frequencies approach any accessible latent distribution.
The statement is deterministic on the sequence of words. -/
noncomputable section
open Classical Finset MeasureTheory Filter Set FractalEmpirical FractalTypes FractalEntropyFinite FractalSwitch
open scoped BigOperators Topology ENNReal
set_option maxHeartbeats 600000
namespace FractalLatent

section FiniteLikelihood
variable {V:Type*} [Fintype V] [DecidableEq V]

def freq {n:ℕ} (w:Fin n→V) (v:V) : ℝ := ((histogram w v).val:ℝ)/n

lemma freq_nonneg {n:ℕ} (w:Fin n→V) (v:V) : 0≤freq w v := by unfold freq; positivity

lemma freq_sum {n:ℕ} (hn:0<n) (w:Fin n→V) : ∑ v,freq w v=1 := by
  have h : ∑ v:V,(histogram w v).val=n := by
    unfold histogram
    simpa using sum_card_fiberwise_eq_card_filter (univ:Finset (Fin n)) (univ:Finset V) w
  unfold freq
  rw [←sum_div,←Nat.cast_sum,h,div_self]
  exact_mod_cast hn.ne'

lemma freq_pos_used {n:ℕ} (hn:0<n) (w:Fin n→V) (v:V)
    (hf:0<freq w v) : ∃ i,w i=v := by
  have hh:0<(histogram w v).val := by
    have hh':0<((histogram w v).val:ℝ) :=
      (div_pos_iff.mp hf).resolve_right (by norm_num) |>.1
    exact_mod_cast hh'
  change 0<(univ.filter fun i:Fin n=>w i=v).card at hh
  obtain ⟨i,hi⟩ := card_pos.mp hh
  exact ⟨i,(mem_filter.mp hi).2⟩

lemma prob_log_freq {n:ℕ} (hn:0<n) (w:Fin n→V) (p:V→ℝ)
    (hp:∀ i,0<p (w i)) :
    Real.log (prob p w)=(n:ℝ)*∑ v,freq w v*Real.log (p v) := by
  have hp' : ∀ v:V,p v^(histogram w v).val≠0 := by
    intro v
    by_cases h:(histogram w v).val=0
    · simp [h]
    · have hf:0<freq w v:=by unfold freq; exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hn)
      obtain ⟨i,hi⟩:=freq_pos_used hn w v hf
      exact pow_ne_zero _ ((hi ▸ hp i).ne')
  rw [prob_histogram,Real.log_prod (fun v _=>hp' v),mul_sum]
  apply sum_congr rfl
  intro v _
  rw [Real.log_pow]
  unfold freq
  have hn0:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  field_simp

lemma weighted_log_bound (a b:ℝ) (ha:0≤a) (hb:0≤b) (h:0<a→0<b) :
    a*Real.log b ≤ a*Real.log a + b-a := by
  rcases eq_or_lt_of_le ha with ha'|ha'
  · rw [←ha']; simp; exact hb
  · have hb':0<b:=h ha'
    have hh:=Real.log_le_sub_one_of_pos (div_pos hb' ha')
    rw [Real.log_div hb'.ne' ha'.ne'] at hh
    have hh':=mul_le_mul_of_nonneg_left hh ha
    have hn:a≠0:=ha'.ne'
    field_simp at hh'
    -- use multiplication/division cancellation without changing inequalities
    nlinarith

lemma likelihood_upper {n:ℕ} (hn:0<n) (w:Fin n→V) (p:V→ℝ)
    (hp:∀ v,0≤p v) (hs:∑ v,p v=1) :
    prob p w ≤ Real.exp (-(n:ℝ)*entropy (freq w)) := by
  have hprob:=prob_nonneg p hp w
  rcases eq_or_lt_of_le hprob with hzero|hpos
  · rw [←hzero]; positivity
  · have hp' (i:Fin n):0<p (w i) := by
      apply lt_of_le_of_ne (hp _)
      intro h
      have hh: prob p w=0:=by
        unfold prob
        exact prod_eq_zero (mem_univ i) h.symm
      exact hpos.ne' hh
    have hineq (v:V): freq w v*Real.log (p v)≤
        freq w v*Real.log (freq w v)+p v-freq w v :=
      weighted_log_bound _ _ (freq_nonneg w v) (hp v) (fun hf=>by
        obtain ⟨i,hi⟩:=freq_pos_used hn w v hf
        simpa only [hi] using hp' i)
    have hh:=sum_le_sum (fun v (_:v∈(univ:Finset V))=>hineq v)
    rw [sum_sub_distrib,sum_add_distrib,hs,freq_sum hn] at hh
    have hH : entropy (freq w)=-(∑ v,freq w v*Real.log (freq w v)) := by
      unfold entropy
      simp_rw [Real.negMulLog_def,neg_mul]
      exact sum_neg_distrib (s:=(univ:Finset V)) (f:=fun v=>freq w v*Real.log (freq w v))
    have hlog := prob_log_freq hn w p hp'
    rw [←Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [hlog,hH]
    have hn':0≤(n:ℝ):=by positivity
    nlinarith [mul_le_mul_of_nonneg_left hh hn']

end FiniteLikelihood

lemma latent_prod_continuous {n:ℕ} (d:Fin 4) (w:Fin n→Fin 4) :
    Continuous (fun z:Circle=>prob (latent d z) w) :=
  priorWord_continuous (latent d) (latent_continuous d) w

lemma latent_prod_integrable {n:ℕ} (d:Fin 4) (w:Fin n→Fin 4) :
    Integrable (fun z:Circle=>prob (latent d z) w) circleLaw :=
  (latent_prod_continuous d w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem repeated_mixture {n:ℕ} (d:Fin 4) (w:Fin n→Fin 4) :
    P (fun _=>d) w=((∫ z:Circle,prob (latent d z) w ∂circleLaw)+
      ∫ z:Circle,prob (latent (move false d) z) w ∂circleLaw)/2 :=
  c4_mixture _ _

theorem P_likelihood_upper {n:ℕ} (hn:0<n) (d:Fin 4) (w:Fin n→Fin 4) :
    P (fun _=>d) w ≤ Real.exp (-(n:ℝ)*entropy (freq w)) := by
  rw [repeated_mixture]
  have h (e:Fin 4) : (∫ z:Circle,prob (latent e z) w ∂circleLaw)≤
      Real.exp (-(n:ℝ)*entropy (freq w)) := by
    have h:=integral_mono (latent_prod_integrable e w)
      (integrable_const (Real.exp (-(n:ℝ)*entropy (freq w))))
      (fun z=>likelihood_upper hn w (latent e z) (latent_nonneg e z) (latent_sum e z))
    simpa using h
  linarith [h d,h (move false d)]

def around (d:Fin 4) (z₀:Circle) (r:ℝ) : Set Circle :=
  ⋂ y:Fin 4, if 0<latent d z₀ y then {z| r*latent d z₀ y<latent d z y} else univ

lemma around_open (d:Fin 4) (z₀:Circle) (r:ℝ): IsOpen (around d z₀ r) := by
  unfold around
  apply isOpen_iInter_of_finite
  intro y
  split_ifs
  · exact isOpen_lt continuous_const (latent_continuous d y)
  · exact isOpen_univ

lemma around_contains (d:Fin 4) (z₀:Circle) (r:ℝ) (hr:r<1) : z₀∈around d z₀ r := by
  unfold around
  apply mem_iInter.mpr
  intro y
  split_ifs with h
  · exact mul_lt_of_lt_one_left h hr
  · exact mem_univ _

lemma around_bound (d:Fin 4) (z₀ z:Circle) (r:ℝ) (h:z∈around d z₀ r) (y:Fin 4) :
    r*latent d z₀ y≤latent d z y := by
  rcases eq_or_lt_of_le (latent_nonneg d z₀ y) with h0|h0
  · rw [←h0,mul_zero]; exact latent_nonneg d z y
  · have he:=mem_iInter.mp h y
    rw [if_pos h0] at he
    exact (show _<_ from he).le

theorem latent_prior_lower (d:Fin 4) (z₀:Circle) (r:ℝ) (hr:0<r) (hr1:r<1) :
    ∃ C>0, ∀ (n:ℕ) (w:Fin n→Fin 4),
      C*(r^n*prob (latent d z₀) w)≤ (∫ z:Circle,prob (latent d z) w ∂circleLaw) := by
  let E:=around d z₀ r
  have hE:MeasurableSet E:=(around_open d z₀ r).measurableSet
  have hc:0<circleLaw.real E := ENNReal.toReal_pos
    ((around_open d z₀ r).measure_pos circleLaw ⟨z₀,around_contains d z₀ r hr1⟩).ne'
    (measure_ne_top _ _)
  refine ⟨circleLaw.real E,hc,fun n w=>?_⟩
  have hdom (z:Circle):
      E.indicator (fun _=>r^n*prob (latent d z₀) w) z ≤ prob (latent d z) w := by
    by_cases hz:z∈E
    · rw [Set.indicator_of_mem hz]
      unfold prob
      have ht:=prod_le_prod₀ (s:=univ) (f:=fun i:Fin n=>r*latent d z₀ (w i))
        (g:=fun i:Fin n=>latent d z (w i)) (fun i _=>mul_nonneg hr.le (latent_nonneg d z₀ _))
        (fun i _=>around_bound d z₀ z r hz (w i))
      simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using ht
    · rw [Set.indicator_of_notMem hz]; exact prob_nonneg _ (latent_nonneg d z) _
  have h:=integral_mono ((integrable_const _).indicator hE) (latent_prod_integrable d w) hdom
  rw [integral_indicator_const _ hE,smul_eq_mul] at h
  exact h

theorem P_prior_lower (d e:Fin 4) (hd:e=d∨e=move false d) (z₀:Circle) (r:ℝ) (hr:0<r) (hr1:r<1) :
    ∃ C>0, ∀ (n:ℕ) (w:Fin n→Fin 4), C*(r^n*prob (latent e z₀) w) ≤ P (fun _=>d) w := by
  obtain ⟨C,hC,h⟩:=latent_prior_lower e z₀ r hr hr1
  refine ⟨C/2,by positivity,fun n w=>?_⟩
  rw [repeated_mixture]
  have h' (a:Fin 4): 0≤(∫ z:Circle,prob (latent a z) w ∂circleLaw):=
    integral_nonneg (fun z=>prob_nonneg _ (latent_nonneg a z) _)
  rcases hd with he|he
  · rw [he] at h ⊢
    nlinarith [h n w,h' (move false d)]
  · rw [he] at h ⊢
    nlinarith [h n w,h' d]


/-- Every sequence typical for one accessible latent probability has its exact
local exponent. The support condition accommodates delta endpoints: no symbol of
zero target probability may occur. -/
theorem typical_local (d e:Fin 4) (hd:e=d∨e=move false d) (z₀:Circle)
    (w:(n:ℕ)→Fin (n+1)→Fin 4)
    (hw:∀ v,Tendsto (fun n=>freq (w n) v) atTop (𝓝 (latent e z₀ v)))
    (hsupp:∀ n i,0<latent e z₀ (w n i)) :
    Tendsto (fun n=>localRate n (P (fun _=>d) (w n))) atTop
      (𝓝 (entropy (latent e z₀)/Real.log 4)) := by
  let p:=latent e z₀
  let H:=entropy p
  let L:=Real.log 4
  have hL:0<L:=Real.log_pos (by norm_num)
  change Tendsto (fun n=>localRate n (P (fun _=>d) (w n))) atTop (𝓝 (H/L))
  have hentropy:Tendsto (fun n=>entropy (freq (w n))) atTop (𝓝 H) := by
    unfold entropy H
    exact tendsto_finsetSum _ (fun v _=>Real.continuous_negMulLog.continuousAt.tendsto.comp (hw v))
  have hcross:Tendsto (fun n=>∑ v,freq (w n) v*Real.log (p v)) atTop (𝓝 (-H)) := by
    have h:=tendsto_finsetSum (univ:Finset (Fin 4)) (fun v _=>(hw v).mul_const (Real.log (p v)))
    have hh:∑ v,p v*Real.log (p v)= -H:=by
      unfold H entropy
      simp_rw [Real.negMulLog_def,neg_mul,sum_neg_distrib,neg_neg]
    rw [hh] at h
    exact h
  apply tendsto_order.2
  constructor
  · intro a ha
    have h:∀ᶠ n in atTop,a<entropy (freq (w n))/L :=
      (hentropy.div_const L).eventually (lt_mem_nhds ha)
    filter_upwards [h] with n hn
    have hh := P_likelihood_upper (by omega : 0<n+1) d (w n)
    have hlog:=Real.log_le_log (P_positive _ _) hh
    rw [Real.log_exp] at hlog
    have hc:0<(n:ℝ)+1:=by positivity
    have hb:entropy (freq (w n))/L ≤ localRate n (P (fun _=>d) (w n)) := by
      unfold localRate
      apply (le_div_iff₀ (mul_pos hc hL)).2
      have hL0:L≠0:=hL.ne'
      change entropy (freq (w n))/L * (((n:ℝ)+1)*L)≤ -Real.log (P (fun _=>d) (w n))
      rw [show entropy (freq (w n))/L * (((n:ℝ)+1)*L)=((n:ℝ)+1)*entropy (freq (w n)) by field_simp <;> ring]
      push_cast at hlog
      linarith
    exact hn.trans_le hb
  · intro a ha
    let δ:ℝ:=(a-H/L)/2
    have hδ:0<δ:=by dsimp [δ]; linarith
    let r:=Real.exp (-δ*L)
    have hr:0<r:=Real.exp_pos _
    have hr1:r<1:=Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) hL)
    obtain ⟨C,hC,hlo⟩:=P_prior_lower d e hd z₀ r hr hr1
    have hconst:Tendsto (fun n:ℕ=>Real.log C/((n:ℝ)+1)) atTop (𝓝 0) := by
      have hh:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=by
        simpa [Function.comp_def,Nat.cast_add] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hh).const_mul (Real.log C)
    have hbound : Tendsto (fun n:ℕ=> -(Real.log C/((n:ℝ)+1)+Real.log r+
        ∑ v,freq (w n) v*Real.log (p v))/L) atTop (𝓝 (H/L+δ)) := by
      have hh:Real.log r= -δ*L:=Real.log_exp _
      have ht:=((hconst.add_const (Real.log r)).add hcross).neg.div_const L
      convert ht using 1
      rw [zero_add,hh]
      field_simp [hL.ne']
      ring
    have hsmall:H/L+δ<a:=by dsimp [δ]; linarith
    filter_upwards [hbound.eventually (gt_mem_nhds hsmall)] with n hn
    have hb:=hlo (n+1) (w n)
    have hp:0<prob p (w n):=prod_pos (fun i _=>hsupp n i)
    have hlog:=Real.log_le_log (mul_pos hC (mul_pos (pow_pos hr _) hp)) hb
    rw [Real.log_mul hC.ne' (mul_ne_zero (pow_ne_zero _ hr.ne') hp.ne'),
      Real.log_mul (pow_ne_zero _ hr.ne') hp.ne',
      Real.log_pow,prob_log_freq (by omega : 0<n+1) (w n) p (hsupp n)] at hlog
    have hle:localRate n (P (fun _=>d) (w n)) ≤
        -(Real.log C/((n:ℝ)+1)+Real.log r+∑ v,freq (w n) v*Real.log (p v))/L := by
      unfold localRate
      have hn0:0<(n:ℝ)+1:=by positivity
      apply (div_le_iff₀ (mul_pos hn0 hL)).2
      change -Real.log (P (fun _=>d) (w n))≤
        (-(Real.log C/((n:ℝ)+1)+Real.log r+∑ v,freq (w n) v*Real.log (p v))/L)*(((n:ℝ)+1)*L)
      rw [show (-(Real.log C/((n:ℝ)+1)+Real.log r+∑ v,freq (w n) v*Real.log (p v))/L)*(((n:ℝ)+1)*L)
        = -(Real.log C+((n:ℝ)+1)*Real.log r+((n:ℝ)+1)*(∑ v,freq (w n) v*Real.log (p v))) by field_simp [hL.ne',hn0.ne'] <;> ring]
      push_cast at hlog
      linarith
    exact hle.trans_lt hn

theorem typical_switch_local (d e:Fin 4) (hd:e=d∨e=move false d) (z₀:Circle)
    (w:(n:ℕ)→Fin (n+1)→Fin 4)
    (hw:∀ v,Tendsto (fun n=>freq (w n) v) atTop (𝓝 (latent e z₀ v)))
    (hsupp:∀ n i,0<latent e z₀ (w n i))
    (a:(n:ℕ)→Fin (n+1)→Bool) (i:(n:ℕ)→Fin (n+1))
    (ha:∀ n j,j≠i n→a n j=false) :
    Tendsto (fun n=>localRate n (Q (a n) (fun _=>d) (w n))) atTop
      (𝓝 (entropy (latent e z₀)/Real.log 4)) :=
  (local_exponent_iff a i ha (fun _ _=>d) w _).2 (typical_local d e hd z₀ w hw hsupp)

#print axioms typical_local
#print axioms typical_switch_local
#print axioms likelihood_upper
#print axioms P_likelihood_upper
#print axioms P_prior_lower
end FractalLatent
