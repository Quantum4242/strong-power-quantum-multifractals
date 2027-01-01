import FractalOverlapFisher

/-! Exponential concentration of all empirical Fisher balls, measurable
prior balls, and actual mixture testing across an intermediate and exterior
annulus. This is the finite quantitative bridge for the T4 squeeze. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalOverlap
open FractalEmpirical FractalTest FractalMixture
variable {V K Ω:Type*} [Fintype V] [DecidableEq V] [Fintype K] [MeasurableSpace Ω]

def ballScale (V:Type*) [Fintype V] (B:ℝ) := ((Fintype.card V:ℝ)+1)*B

lemma empirical_fisher_tail (u p:V→ℝ) (hu:∀ v,0<u v) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B) (hk:Fintype.card K≠0)
    (r:ℝ) (hr:0<r) (hr':r≤1/4) :
    mass (K:=K) p {w | ballScale V B*r≤fisher u (fun v=>empirical v w) p}≤
      (Fintype.card V:ℝ)*2*Real.exp (-(Fintype.card K:ℝ)*r^2/4) := by
  have hU:=mass_union_bound (K:=K) p hp (fun v:V=>{w | r≤|empirical v w-p v|})
    {w | ballScale V B*r≤fisher u (fun v=>empirical v w) p} (by
      intro w hw
      by_contra! hx
      change ballScale V B*r≤fisher u (fun v=>empirical v w) p at hw
      have h0 (v:V): |delta u (fun v=>empirical v w) p v|≤B*r := by
        unfold delta
        rw [abs_div,abs_of_pos (Real.sqrt_pos.2 (hu v)),div_eq_mul_inv]
        simp_rw [one_div] at hb
        calc
          _≤r*(Real.sqrt (u v))⁻¹:=mul_le_mul_of_nonneg_right (lt_of_not_ge (hx v)).le (by positivity)
          _≤r*B :=mul_le_mul_of_nonneg_left (hb v) hr.le
          _=_:=by ring
      have h1 (v:V): delta u (fun v=>empirical v w) p v^2≤(B*r)^2 := by
        rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h0 v) 2
      have h2:euSq (delta u (fun v=>empirical v w) p)≤(Fintype.card V:ℝ)*(B*r)^2 := by
        unfold euSq
        refine (sum_le_sum fun v _=>h1 v).trans_eq ?_
        simp
      rw [←euNorm_sq] at h2
      change fisher u (fun v=>empirical v w) p^2≤_ at h2
      have h3:=pow_le_pow_left₀ (show 0≤ballScale V B*r by unfold ballScale; positivity) hw 2
      have h4: (Fintype.card V:ℝ)*(B*r)^2 < (ballScale V B*r)^2 := by
        unfold ballScale
        have hn:(0:ℝ)≤(Fintype.card V:ℝ):=by positivity
        have hp':0<(B*r)^2:=by positivity
        nlinarith [mul_pos (show 0<(Fintype.card V:ℝ)^2+(Fintype.card V:ℝ)+1 by positivity) hp']
      exact (not_lt_of_ge (h3.trans h2)) h4)
  refine hU.trans ((sum_le_sum fun v _=>empirical_abs_tail (K:=K) p hp hs v hk r hr.le hr').trans_eq ?_)
  simp
  ring

def empBall (u:V→ℝ) (R:ℝ) : Set (K→V) :=
  {w|fisher u (fun v=>empirical v w) u<R}
def priorBall (u:V→ℝ) (p:Ω→V→ℝ) (R:ℝ):Set Ω :=
  {ω|fisher u (p ω) u<R}

lemma priorBall_measurable (u:V→ℝ) (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
    (R:ℝ) : MeasurableSet (priorBall u p R) := by
  apply measurableSet_lt _ measurable_const
  unfold fisher euNorm euSq delta
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ (fun v _=>((hm v).sub measurable_const).div_const _ |>.pow_const _))

lemma priorBall_mono (u:V→ℝ) (p:Ω→V→ℝ) {a b:ℝ} (h:a≤b) :
    priorBall u p a⊆priorBall u p b := fun _ hx=>lt_of_lt_of_le hx h

def tailError (V K:Type*) [Fintype V] [Fintype K] (r:ℝ) :=
  (Fintype.card V:ℝ)*2*Real.exp (-(Fintype.card K:ℝ)*r^2/4)

lemma tailError_nonneg (r:ℝ):0≤tailError V K r:=by unfold tailError; positivity

lemma empirical_ball_inside (u p:V→ℝ) (hu:∀ v,0<u v) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B) (hk:Fintype.card K≠0)
    (r:ℝ) (hr:0<r) (hr':r≤1/4) (A R:ℝ)
    (hA:fisher u p u<A) (hR:A+ballScale V B*r≤R) :
    1-tailError V K r≤mass (K:=K) p (empBall u R) := by
  have hset : (empBall (K:=K) u R)ᶜ⊆{w|ballScale V B*r≤fisher u (fun v=>empirical v w) p} := by
    intro w hw
    change ¬fisher u (fun v=>empirical v w) u<R at hw
    change ballScale V B*r≤fisher u (fun v=>empirical v w) p
    have ht:=fisher_triangle u (fun v=>empirical v w) p u
    linarith [not_lt.mp hw]
  have h:mass p ((empBall (K:=K) u R)ᶜ)≤tailError V K r :=
    (mass_mono_set p hp _ _ hset).trans (empirical_fisher_tail u p hu hp hs B hB hb hk r hr hr')
  rw [mass_compl p hs] at h
  linarith

lemma empirical_ball_outside (u p:V→ℝ) (hu:∀ v,0<u v) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B) (hk:Fintype.card K≠0)
    (r:ℝ) (hr:0<r) (hr':r≤1/4) (A R:ℝ)
    (hA:A≤fisher u p u) (hR:R+ballScale V B*r≤A) :
    mass p (empBall (K:=K) u R)≤tailError V K r := by
  have hset : (empBall (K:=K) u R)⊆{w|ballScale V B*r≤fisher u (fun v=>empirical v w) p} := by
    intro w hw
    change fisher u (fun v=>empirical v w) u<R at hw
    change ballScale V B*r≤fisher u (fun v=>empirical v w) p
    have ht:=fisher_triangle u p (fun v=>empirical v w) u
    rw [fisher_symm u p (fun v=>empirical v w)] at ht
    linarith
  exact (mass_mono_set p hp _ _ hset).trans (empirical_fisher_tail u p hu hp hs B hB hb hk r hr hr')

variable (ν:Measure Ω) [IsProbabilityMeasure ν]
variable (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
variable (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
include hm hn hs
def priorMass (u:V→ℝ) (R:ℝ) := ν.real (priorBall u p R)

theorem mixture_inside_lower (u:V→ℝ) (hu:∀ v,0<u v)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B) (hk:Fintype.card K≠0)
    (r:ℝ) (hr:0<r) (hr':r≤1/4) (A R:ℝ) (hR:A+ballScale V B*r≤R) :
    (1-tailError V K r)*priorMass ν p u A ≤
      mixMass (K:=K) ν p (empBall u R) := by
  let E:=priorBall u p A
  have hE:MeasurableSet E:=priorBall_measurable u p hm A
  let c:=1-tailError V K r
  have hi:Integrable (E.indicator (fun _=>c)) ν:=(integrable_const c).indicator hE
  have hmono (ω:Ω): E.indicator (fun _=>c) ω≤mass (p ω) (empBall (K:=K) u R) := by
    by_cases h:ω∈E
    · rw [Set.indicator_of_mem h]
      exact empirical_ball_inside u (p ω) hu (hn ω) (hs ω) B hB hb hk r hr hr' A R h hR
    · rw [Set.indicator_of_notMem h]
      exact mass_nonneg _ (hn ω) _
  unfold mixMass priorMass
  calc
    _=∫ ω,E.indicator (fun _=>c) ω ∂ν:=by
      rw [integral_indicator_const c hE]; change _=ν.real E*c; unfold c E; ring
    _≤_:=integral_mono hi (integrable_mass ν p hm hn hs _) hmono

theorem mixture_inside_upper (u:V→ℝ) (hu:∀ v,0<u v)
    (B:ℝ) (hB:0<B) (hb:∀ v,1/Real.sqrt (u v)≤B) (hk:Fintype.card K≠0)
    (r s:ℝ) (hr:0<r) (hr':r≤1/4) (hs':0<s) (hs'':s≤1/4)
    (A C R:ℝ) (hAC:A≤C)
    (hR:R+ballScale V B*r≤A) (hC:R+ballScale V B*s≤C) :
    mixMass (K:=K) ν p (empBall u R)≤priorMass ν p u A+
      tailError V K r*priorMass ν p u C+tailError V K s := by
  let E:=priorBall u p A
  let F:=priorBall u p C
  let c:=tailError V K r
  let d:=tailError V K s
  have hE:MeasurableSet E:=priorBall_measurable u p hm A
  have hF:MeasurableSet F:=priorBall_measurable u p hm C
  have hi:Integrable (E.indicator (fun _=>(1:ℝ))) ν:=(integrable_const 1).indicator hE
  have hj:Integrable (F.indicator (fun _=>c)) ν:=(integrable_const c).indicator hF
  have hmono (ω:Ω): mass (p ω) (empBall (K:=K) u R)≤
      E.indicator (fun _=>1) ω+F.indicator (fun _=>c) ω+d := by
    by_cases h:ω∈E
    · have hf:ω∈F:=priorBall_mono u p hAC h
      rw [Set.indicator_of_mem h,Set.indicator_of_mem hf]
      exact (mass_le_one _ (hn ω) (hs ω) _).trans (by linarith [tailError_nonneg (V:=V) (K:=K) r,tailError_nonneg (V:=V) (K:=K) s])
    · rw [Set.indicator_of_notMem h,zero_add]
      by_cases hf:ω∈F
      · rw [Set.indicator_of_mem hf]
        exact (empirical_ball_outside u (p ω) hu (hn ω) (hs ω) B hB hb hk r hr hr' A R
          (not_lt.mp h) hR).trans (by linarith [tailError_nonneg (V:=V) (K:=K) s])
      · rw [Set.indicator_of_notMem hf,zero_add]
        exact empirical_ball_outside u (p ω) hu (hn ω) (hs ω) B hB hb hk s hs' hs'' C R
          (not_lt.mp hf) hC
  unfold mixMass priorMass
  calc
    _≤∫ ω,(E.indicator (fun _=>(1:ℝ)) ω+F.indicator (fun _=>c) ω+d) ∂ν :=
      integral_mono (integrable_mass ν p hm hn hs _) ((hi.add hj).add (integrable_const d)) hmono
    _=_ := by
      change (∫ ω,((E.indicator (fun _=>(1:ℝ))+F.indicator (fun _=>c)) ω+(fun _=>d) ω) ∂ν)=_
      rw [integral_add (hi.add hj) (integrable_const d)]
      change (∫ ω,E.indicator (fun _=>(1:ℝ)) ω+F.indicator (fun _=>c) ω ∂ν)+_ = _
      rw [integral_add hi hj,integral_indicator_const 1 hE,integral_indicator_const c hF]
      simp [E,F,c,d]
      ring

theorem overlap_ball_lower (u:V→ℝ) (hu:∀ v,0≤u v) (R:ℝ)
    (h:∀ w:K→V,w∈empBall u R→mixture ν p w≤prob u w) :
    mixMass (K:=K) ν p (empBall u R)≤overlap (K:=K) ν p u := by
  rw [mixMass_sum ν p hm hn hs]
  unfold overlap
  apply sum_le_sum
  intro w _
  by_cases hw:w∈empBall u R
  · simp [hw,min_eq_left (h w hw)]
  · simp [hw]
    exact ⟨mixture_nonneg (K:=K) ν p hn w,prob_nonneg u hu w⟩

#print axioms empirical_fisher_tail
#print axioms empirical_ball_inside
#print axioms empirical_ball_outside
#print axioms mixture_inside_lower
#print axioms mixture_inside_upper
#print axioms overlap_ball_lower
end FractalOverlap
