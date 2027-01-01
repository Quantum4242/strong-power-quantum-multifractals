import FractalOverlapChernoff

/-! Fisher geometry on the finite alphabet, actual directional net, and the
finite sharp radial tail retaining arbitrarily large fractions of coefficient
1/2. This is the moderate-deviation input in Supplement D §4. -/
noncomputable section
open Classical Finset Filter Set
open scoped Topology BigOperators
namespace FractalOverlap
open FractalEmpirical FractalTest
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def dot (x y:V→ℝ) : ℝ := ∑ v,x v*y v
def euSq (x:V→ℝ) : ℝ := ∑ v,(x v)^2
def euNorm (x:V→ℝ) : ℝ := Real.sqrt (euSq x)
def delta (u p q:V→ℝ) : V→ℝ := fun v => (p v-q v)/Real.sqrt (u v)
def fisher (u p q:V→ℝ) : ℝ := euNorm (delta u p q)

lemma euSq_nonneg (x:V→ℝ): 0≤euSq x := sum_nonneg fun _ _=>sq_nonneg _
lemma euNorm_nonneg (x:V→ℝ): 0≤euNorm x := Real.sqrt_nonneg _
lemma euNorm_sq (x:V→ℝ): euNorm x^2=euSq x := Real.sq_sqrt (euSq_nonneg x)
lemma fisher_nonneg (u p q:V→ℝ):0≤fisher u p q:=euNorm_nonneg _
lemma dot_self (x:V→ℝ):dot x x=euSq x:=by simp [dot,euSq,pow_two]

lemma euSq_cont : Continuous (euSq : (V→ℝ)→ℝ) := by
  unfold euSq
  exact continuous_finsetSum _ fun v _=>(continuous_apply v).pow 2

lemma dot_cont (x:V→ℝ) : Continuous (dot x) := by
  unfold dot
  exact continuous_finsetSum _ fun v _=>continuous_const.mul (continuous_apply v)

lemma coord_sq_le (x:V→ℝ) (v:V): x v^2≤euSq x :=
  single_le_sum (fun _ _=>sq_nonneg _) (mem_univ v)

lemma eu_triangle (x y:V→ℝ) : euNorm (x+y)≤euNorm x+euNorm y := by
  have hcs: (dot x y)^2≤euSq x*euSq y := sum_mul_sq_le_sq_mul_sq _ _ _
  have hdot: dot x y≤euNorm x*euNorm y := by
    have hnorm: euNorm x≥0 ∧ euNorm y≥0 := ⟨euNorm_nonneg _,euNorm_nonneg _⟩
    have hx:=euNorm_sq x
    have hy:=euNorm_sq y
    rw [←hx,←hy,←mul_pow] at hcs
    nlinarith [sq_nonneg (dot x y),mul_nonneg hnorm.1 hnorm.2]
  have he:euSq (x+y)=euSq x+euSq y+2*dot x y := by
    unfold euSq dot
    simp only [Pi.add_apply,add_pow_two,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
    ring_nf
    rw [←sum_mul]
    ring
  have hsq := euNorm_sq (x+y)
  rw [he,←euNorm_sq x,←euNorm_sq y] at hsq
  nlinarith [euNorm_nonneg x,euNorm_nonneg y,euNorm_nonneg (x+y)]

lemma fisher_triangle (u p q r:V→ℝ) :
    fisher u p r≤fisher u p q+fisher u q r := by
  have h:delta u p r=delta u p q+delta u q r := by
    funext v; simp [delta,Pi.add_apply]; ring
  rw [fisher,h]
  exact eu_triangle _ _

lemma fisher_symm (u p q:V→ℝ) : fisher u p q=fisher u q p := by
  unfold fisher euNorm euSq delta
  congr 1
  congr 1
  funext v
  ring

def tangent (u:V→ℝ) : Set (V→ℝ) :=
  {h|euSq h=1 ∧ dot (fun v=>Real.sqrt (u v)) h=0}

lemma tangent_compact (u:V→ℝ) : IsCompact (tangent u) := by
  have hc : IsClosed (tangent u) := (isClosed_eq euSq_cont continuous_const).inter
    (isClosed_eq (dot_cont _) continuous_const)
  have hb : IsCompact (Set.pi Set.univ (fun _:V=>Set.Icc (-1:ℝ) 1)) :=
    isCompact_univ_pi (fun _=>isCompact_Icc)
  apply hb.of_isClosed_subset hc
  intro h hh
  change ∀ v∈Set.univ, h v∈Set.Icc (-1:ℝ) 1
  intro v _
  have hz:=coord_sq_le h v
  rw [hh.1] at hz
  constructor <;> nlinarith

/-- Compactness produces a genuine finite angular net, independent of the
sample count. Any κ<1 is admissible. -/
theorem finite_tangent_net (u:V→ℝ) (κ:ℝ) (hκ:κ<1) :
    ∃ T:Finset (V→ℝ), (∀ h∈T,h∈tangent u) ∧
      ∀ x∈tangent u, ∃ h∈T, κ<dot h x := by
  let C: (V→ℝ)→Set (V→ℝ):=fun h=>{x | κ<dot h x}
  have hC (h:V→ℝ) : IsOpen (C h) := isOpen_lt continuous_const (dot_cont h)
  have hcover : tangent u⊆⋃ h∈tangent u,C h := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x,hx,?_⟩
    change κ<dot x x
    rwa [dot_self,hx.1]
  obtain ⟨T,hT,hfin,hc⟩:∃ T:Set (V→ℝ), T⊆tangent u ∧ T.Finite ∧ tangent u⊆⋃ h∈T,C h :=
    (tangent_compact u).elim_finite_subcover_image (fun h _=>hC h) hcover
  refine ⟨hfin.toFinset,fun h hh=>hT (hfin.mem_toFinset.mp hh),?_⟩
  intro x hx
  obtain ⟨h,hh,hh'⟩:=Set.mem_iUnion₂.mp (hc hx)
  exact ⟨h,hfin.mem_toFinset.mpr hh,hh'⟩

lemma delta_tangent (u p q:V→ℝ) (hu:∀ v,0<u v) (hp:∑ v,p v=∑ v,q v)
    (hr:0<fisher u p q) :
    (fun v=>delta u p q v/fisher u p q)∈tangent u := by
  constructor
  · unfold euSq
    simp only [div_pow,←sum_div]
    have he:=euNorm_sq (delta u p q)
    unfold fisher at hr ⊢
    rw [←euSq,←he,div_self (pow_ne_zero _ hr.ne')]
  · unfold dot delta
    have he (v:V):Real.sqrt (u v)*((p v-q v)/Real.sqrt (u v)/fisher u p q)
        =(p v-q v)/fisher u p q := by
      have hs:Real.sqrt (u v)≠0:=ne_of_gt (Real.sqrt_pos.2 (hu v))
      field_simp
    simp_rw [he,←sum_div,sum_sub_distrib,hp,sub_self,zero_div]

lemma dot_delta_norm (u p q h:V→ℝ) :
    dot h (fun v=>delta u p q v/fisher u p q)*fisher u p q =
      dot h (delta u p q) := by
  by_cases he:fisher u p q=0
  · have hz:euSq (delta u p q)=0 := by
      rw [←euNorm_sq]; change fisher u p q^2=0; simp [he]
    have h0 (v:V):delta u p q v=0:=by nlinarith [coord_sq_le (delta u p q) v]
    simp [dot,h0,he]
  · unfold dot
    simp_rw [←mul_div_assoc,←sum_div]
    field_simp

lemma empirical_expect (w:K→V) (f:V→ℝ) (hk:Fintype.card K≠0) :
    ∑ v,empirical v w*f v = sampleSum f w/(Fintype.card K:ℝ) := by
  unfold empirical sampleSum
  simp_rw [div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [FractalEmpirical.indicator]

lemma empirical_sum (w:K→V) (hk:Fintype.card K≠0) : ∑ v,empirical v w=1 := by
  have h:=empirical_expect w (fun _=>1) hk
  simp [sampleSum] at h
  have hk': (Fintype.card K:ℝ)≠0:=by exact_mod_cast hk
  rwa [div_self hk'] at h

def score (u h:V→ℝ) (v:V):ℝ:=h v/Real.sqrt (u v)

lemma score_mean (u h:V→ℝ) (hu:∀ v,0<u v) (hh:h∈tangent u) :
    ∑ v,u v*score u h v=0 := by
  have he (v:V):u v*score u h v=Real.sqrt (u v)*h v := by
    unfold score
    have hs:=Real.sq_sqrt (hu v).le
    have hn:Real.sqrt (u v)≠0:=ne_of_gt (Real.sqrt_pos.2 (hu v))
    field_simp
    simp [hs,mul_comm]
  simp_rw [he]
  exact hh.2

lemma score_variance (u h:V→ℝ) (hu:∀ v,0<u v) (hh:h∈tangent u) :
    ∑ v,u v*(score u h v)^2=1 := by
  have he (v:V):u v*(score u h v)^2=(h v)^2 := by
    unfold score
    rw [div_pow,Real.sq_sqrt (hu v).le,mul_div_cancel₀ _ (hu v).ne']
  simp_rw [he]
  exact hh.1

lemma score_abs (u h:V→ℝ) (hu:∀ v,0<u v) (hh:h∈tangent u)
    (B:ℝ) (hb:∀ v,1/Real.sqrt (u v)≤B) (v:V) :
    |score u h v|≤B := by
  have hz:=coord_sq_le h v
  rw [hh.1] at hz
  have hm:|h v|≤1:=by nlinarith [sq_abs (h v),abs_nonneg (h v)]
  unfold score
  rw [abs_div,abs_of_pos (Real.sqrt_pos.2 (hu v))]
  exact (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _)).trans (hb v)

lemma score_sample (u h:V→ℝ) (hu:∀ v,0<u v) (hh:h∈tangent u)
    (w:K→V) (hk:Fintype.card K≠0) :
    dot h (delta u (fun v=>empirical v w) u)=sampleSum (score u h) w/(Fintype.card K:ℝ) := by
  unfold dot delta
  have he (v:V):h v*((empirical v w-u v)/Real.sqrt (u v)) =
      empirical v w*score u h v-u v*score u h v := by unfold score; ring
  simp_rw [he,sum_sub_distrib,score_mean u h hu hh,sub_zero]
  exact empirical_expect w _ hk

/-- Uniform-target radial tail bound, with any chosen fixed near-optimal
direction factor κ provided by a fixed finite net. -/
theorem fisher_reference_tail (u:V→ℝ) (hu:∀ v,0<u v) (hs:∑ v,u v=1)
    (T:Finset (V→ℝ)) (hT:∀ h∈T,h∈tangent u)
    (κ:ℝ) (hκ:0<κ) (hnet:∀ x∈tangent u,∃ h∈T,κ<dot h x)
    (B:ℝ) (hB:0≤B) (hb:∀ v,1/Real.sqrt (u v)≤B)
    (hk:Fintype.card K≠0) (R:ℝ) (hr:0<R) (hsmall:κ*R*B≤1) :
    mass (K:=K) u {w | R≤fisher u (fun v=>empirical v w) u}≤
      (T.card:ℝ)*Real.exp ((Fintype.card K:ℝ)*(-(κ*R)^2/2+(κ*R)^3*B^3)) := by
  let A:(↥T)→Set (K→V):=fun h=>{w | (Fintype.card K:ℝ)*(κ*R)≤sampleSum (score u h.val) w}
  have hU:=mass_union_bound (K:=K) u (fun v=>(hu v).le) A
    {w | R≤fisher u (fun v=>empirical v w) u} (by
      intro w hw
      let q : V→ℝ := fun v=>empirical v w
      have hq:∑ v,q v=∑ v,u v:=by rw [hs]; exact empirical_sum w hk
      have hh:0<fisher u q u:=hr.trans_le hw
      obtain ⟨h,ht,hn⟩:=hnet _ (delta_tangent u q u hu hq hh)
      refine ⟨⟨h,ht⟩,?_⟩
      change (Fintype.card K:ℝ)*(κ*R)≤sampleSum (score u h) w
      have hv:(κ*R)≤dot h (delta u q u) := by
        rw [←dot_delta_norm]
        exact (mul_le_mul_of_nonneg_left hw hκ.le).trans (mul_le_mul_of_nonneg_right hn.le hh.le)
      rw [score_sample u h hu (hT h ht) w hk] at hv
      have hk':(0:ℝ)<(Fintype.card K:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      simpa [mul_comm] using (le_div_iff₀ hk').1 hv)
  refine hU.trans ?_
  have hh (h:↥T): mass (K:=K) u (A h)≤
      Real.exp ((Fintype.card K:ℝ)*(-(κ*R)^2/2+(κ*R)^3*B^3)) := by
    apply directional_moderate u (score u h.val) (fun v=>(hu v).le) hs
      (score_mean u h.val hu (hT h.val h.prop))
      (le_of_eq (score_variance u h.val hu (hT h.val h.prop)))
      B hB (score_abs u h.val hu (hT h.val h.prop) B hb) (κ*R) (mul_nonneg hκ.le hr.le) hsmall
  refine (sum_le_sum fun h _=>hh h).trans_eq ?_
  simp

#print axioms fisher_triangle
#print axioms finite_tangent_net
#print axioms delta_tangent
#print axioms score_mean
#print axioms score_variance
#print axioms score_sample
#print axioms fisher_reference_tail
end FractalOverlap
