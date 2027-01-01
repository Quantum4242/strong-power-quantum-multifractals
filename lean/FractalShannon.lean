import FractalRenyiLow
import FractalEntropyFinite

/-! The Shannon correction of a shared prior is at most the logarithm of
the histogram count. This avoids any regularity assumption on the prior,
any discretization, or a separate differential-entropy argument. -/
noncomputable section
open Finset Classical Filter MeasureTheory Set
open scoped BigOperators Topology Matrix ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
namespace FractalShannon
open FractalHaar FractalSpectral FractalPhysicalLimit FractalRowLimit FractalMarginal
open FractalReturnRate FractalTypes FractalEntropyFinite FractalEmpirical
variable {V:Type*} [Fintype V] [DecidableEq V]

section Generic
variable {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable (ν:Measure Ω) [IsProbabilityMeasure ν] (p:Ω→V→ℝ)
variable (hp:∀ g v,0≤p g v) (hs:∀ g,∑ v,p g v=1)
variable (hc:∀ v,Continuous (fun g=>p g v))

include hc in
theorem priorType_continuous {n:ℕ} (t:V→Fin (n+1)) :
    Continuous (fun g=>typeMass (prob (p g)) t) := by
  unfold typeMass
  exact continuous_finsetSum _ (fun w _=>priorWord_continuous p hc w)

include hc in
theorem typeMass_mixture {n:ℕ} (t:V→Fin (n+1)) :
    typeMass (FractalMixture.mixture ν p) t=∫ g,typeMass (prob (p g)) t ∂ν := by
  unfold typeMass FractalMixture.mixture
  rw [integral_finsetSum]
  intro w hw
  exact priorWord_integrable ν p hc w

include hc in
theorem priorTypeEntropy_continuous (n:ℕ) :
    Continuous (fun g=>entropy (typeMass (prob (K:=Fin n) (p g)))) := by
  unfold entropy
  exact continuous_finsetSum _ (fun t _=>Real.continuous_negMulLog.comp (priorType_continuous p hc t))

include hc in
theorem priorCondEntropy_continuous (n:ℕ) :
    Continuous (fun g=>∑ t:V→Fin (n+1),typeMass (prob (p g)) t*Real.log (typeSize t:ℝ)) := by
  exact continuous_finsetSum _ (fun t _=>(priorType_continuous p hc t).mul continuous_const)

include hc in
theorem integral_entropy_type_split (n:ℕ) :
    (∫ g,entropy (prob (K:=Fin n) (p g)) ∂ν)=
       (∫ g,entropy (typeMass (prob (K:=Fin n) (p g))) ∂ν)+
       ∑ t:V→Fin (n+1),typeMass (FractalMixture.mixture ν p) t*Real.log (typeSize t:ℝ) := by
  have he (g:Ω) := entropy_type_split (prob (K:=Fin n) (p g))
      (fun y z h=>prob_equal_histogram (p g) y z h)
  simp_rw [he]
  rw [integral_add]
  · congr 1
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro t ht
      rw [integral_mul_const,←typeMass_mixture ν p hc t]
    · intro t ht
      exact ((priorType_continuous p hc t).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · exact (priorTypeEntropy_continuous p hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (priorCondEntropy_continuous p hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mixture_entropy_type_split (n:ℕ) :
    entropy (FractalMixture.mixture (K:=Fin n) ν p)=
      entropy (typeMass (FractalMixture.mixture (K:=Fin n) ν p))+
      ∑ t:V→Fin (n+1),typeMass (FractalMixture.mixture ν p) t*Real.log (typeSize t:ℝ) := by
  apply entropy_type_split
  intro y z he
  unfold FractalMixture.mixture
  simp_rw [prob_equal_histogram _ y z he]

include hp hs hc in
theorem mixture_entropy_error (n:ℕ) :
    |entropy (FractalMixture.mixture (K:=Fin n) ν p)-(n:ℝ)*∫ g,entropy (p g) ∂ν|≤
       (Fintype.card V:ℝ)*Real.log (n+1) := by
  classical
  let Q:=FractalMixture.mixture (K:=Fin n) ν p
  let A:=entropy (typeMass Q)
  let D:=∫ g,entropy (typeMass (prob (K:=Fin n) (p g))) ∂ν
  let L:ℝ:=(Fintype.card V:ℝ)*Real.log (n+1)
  have hq:∀ w,0≤Q w:=mixture_nonneg_general ν p hp
  have hi : @Pi.instFintype (Fin n) (fun _=>V) (fun a b=>propDecidable (a=b))
        inferInstance (fun _=>inferInstance) =
        @Pi.instFintype (Fin n) (fun _=>V) (instDecidableEqFin n)
        inferInstance (fun _=>inferInstance) := Subsingleton.elim _ _
  have hq1:∑ w:Fin n→V,Q w=1 := by
    rw [←hi]
    exact FractalMixture.mixture_sum_one (K:=Fin n) ν p (fun v=>(hc v).measurable) hp hs
  have hA:0≤A ∧ A≤L:=type_entropy_bounds Q hq hq1
  have htype (g:Ω) : 0≤entropy (typeMass (prob (K:=Fin n) (p g))) ∧
      entropy (typeMass (prob (K:=Fin n) (p g)))≤L := by
    have hsum : ∑ w:Fin n→V,prob (p g) w=1 := by
      rw [←hi]
      exact FractalMarginal.prob_sum_one (p g) (hs g)
    exact type_entropy_bounds (prob (p g)) (prob_nonneg (p g) (hp g)) hsum
  have hD0:0≤D:=integral_nonneg fun g=>(htype g).1
  have hD1:D≤L:=by
    have hh:=integral_mono (μ:=ν) ((priorTypeEntropy_continuous p hc n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const L) (fun g=>(htype g).2)
    simpa [D] using hh
  have hsplit:=integral_entropy_type_split ν p hc n
  have hsplit2:=mixture_entropy_type_split ν p n
  have hprod (g:Ω):entropy (prob (K:=Fin n) (p g))=(n:ℝ)*entropy (p g):=entropy_product _ (hs g) n
  simp_rw [hprod,integral_const_mul] at hsplit
  change |entropy Q-(n:ℝ)*∫ g,entropy (p g) ∂ν|≤L
  have he : entropy Q-(n:ℝ)*∫ g,entropy (p g) ∂ν=A-D:=by
    change entropy Q=_ at hsplit2
    linarith only [hsplit,hsplit2]
  rw [he,abs_le]
  constructor <;> linarith [hA.1,hA.2,hD0,hD1]

end Generic

def shannonRate (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (n:ℕ) : ℝ :=
  entropy (row B hB (fun _:Fin n=>x))/(n:ℝ)

theorem invisible_shannon_rate (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hx:invisible B hB x) :
    Tendsto (shannonRate B hB x) atTop
      (𝓝 (∫ g,entropy (positionLaw B hB x g) ∂μ hB.eigenvalues)) := by
  let p:=positionLaw B hB x
  let E:=∫ g,entropy (p g) ∂μ hB.eigenvalues
  have hbound (n:ℕ):|entropy (row B hB (fun _:Fin n=>x))-(n:ℝ)*E|≤
      (Fintype.card V:ℝ)*Real.log (n+1) := by
    have hh:=mixture_entropy_error (μ hB.eigenvalues) p (fun g v=>positionLaw_nonneg B hB x g v)
      (positionLaw_mass B hB x hx) (positionLaw_continuous B hB x) n
    have he:row B hB (fun _:Fin n=>x)=FractalMixture.mixture (μ hB.eigenvalues) p :=
      funext (FractalGroupedOrbit.row_eq_mixture_of_invisible B hB x hx)
    rw [he]
    exact hh
  have hlogdiv:Tendsto (fun n:ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall:Tendsto (fun n:ℕ=>(Fintype.card V:ℝ)*(Real.log 2/(n:ℝ)+Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using ((hinv.const_mul (Real.log 2)).add hlogdiv).const_mul (Fintype.card V:ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hsmall ε hε,eventually_gt_atTop (0:ℕ)] with n hsmalln hn
  have hnp:0<(n:ℝ):=by positivity
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hh:Real.log ((n:ℝ)+1)≤Real.log 2+Real.log (n:ℝ):=by
    rw [←Real.log_mul (by norm_num) hnp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  change dist (shannonRate B hB x n) E<ε
  unfold shannonRate
  rw [Real.dist_eq,←mul_div_cancel_right₀ E hnp.ne',←sub_div,abs_div,abs_of_pos hnp]
  have hb := div_le_div_of_nonneg_right (hbound n) hnp.le
  have hc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card V))) hnp.le
  rw [Real.dist_eq,sub_zero,abs_lt] at hsmalln
  rw [mul_comm E (n:ℝ)]
  apply hb.trans_lt
  apply hc.trans_lt
  calc
    _=(Fintype.card V:ℝ)*(Real.log 2/(n:ℝ)+Real.log (n:ℝ)/(n:ℝ)):=by ring
    _<ε:=hsmalln.2

/-- Entropy above a dominant atom, with no independence assumption. -/
theorem entropy_point_upper {W:Type*} [Fintype W] [Nonempty W] (q:W→ℝ)
    (hq:∀ w,0≤q w) (hq1:∑ w,q w=1) (a:W) :
    entropy q≤2+(1-q a)*Real.log (Fintype.card W:ℝ) := by
  classical
  let t:W→ℝ:=fun w=>if w=a then 0 else q w
  have ht:∀ w,0≤t w:=by intro w; dsimp [t]; split_ifs; exact le_rfl; exact hq _
  have hsum:∑ w,t w=1-q a := by
    have he (w:W):t w+(if w=a then q w else 0)=q w:=by dsimp [t]; split_ifs <;> simp
    have hh := Finset.sum_congr (s₁:=univ) rfl (fun w _=>he w)
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ a),hq1] at hh
    linarith
  have he : entropy q=Real.negMulLog (q a)+entropy t := by
    unfold entropy
    have hh (w:W):Real.negMulLog (q w)=
       (if w=a then Real.negMulLog (q w) else 0)+Real.negMulLog (t w):=by
      by_cases hw:w=a <;> simp [t,hw]
    calc
      _=∑ w:W,((if w=a then Real.negMulLog (q w) else 0)+Real.negMulLog (t w)):=
        Finset.sum_congr rfl (fun w _=>hh w)
      _=_:=by rw [sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ a)]
  have htail:=entropy_subprob_bound t ht
  rw [hsum] at htail
  have hqa: q a≤1:=by rw [←hq1]; exact Finset.single_le_sum (fun w _=>hq w) (Finset.mem_univ a)
  have h1:=Real.negMulLog_le_one_sub_self (hq a)
  have h2:=Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hqa)
  rw [he]
  linarith [hq a,hqa]

theorem shannonRate_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (n:ℕ) :
    0≤shannonRate B hB x n := by
  unfold shannonRate
  exact div_nonneg (entropy_nonneg _ (row_nonneg B hB _) (return_le_one B hB _)) (Nat.cast_nonneg _)

theorem visible_shannon_rate (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hx:weight B hB x<1) : Tendsto (shannonRate B hB x) atTop (𝓝 0) := by
  let m:ℝ:=Fintype.card V
  have hret:=repeated_return_tends_one B hB x hx
  have hinv:Tendsto (fun n:ℕ=>(2:ℝ)/(n:ℝ)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2:ℝ)
  have ht:Tendsto (fun n:ℕ=>2/(n:ℝ)+(1-row B hB (fun _:Fin n=>x) (fun _=>x))*Real.log m) atTop (𝓝 0):=by
    simpa using hinv.add (((tendsto_const_nhds:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1)).sub hret).mul_const (Real.log m))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (shannonRate_nonneg B hB x)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    letI : Nonempty V := ⟨x⟩
    let a:Fin n→V:=fun _=>x
    let q:=row B hB a
    have hi : @Pi.instFintype (Fin n) (fun _=>V) (fun a b=>propDecidable (a=b))
        inferInstance (fun _=>inferInstance) =
        @Pi.instFintype (Fin n) (fun _=>V) (instDecidableEqFin n)
        inferInstance (fun _=>inferInstance) := Subsingleton.elim _ _
    have hq1:∑ y:Fin n→V,q y=1:=by rw [←hi]; exact row_sum B hB a
    have h:=entropy_point_upper q (row_nonneg B hB a) hq1 a
    rw [Fintype.card_pi] at h
    simp only [prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at h
    have hnp:0<(n:ℝ):=by positivity
    change entropy q/(n:ℝ)≤2/(n:ℝ)+(1-q a)*Real.log m
    apply (div_le_iff₀ hnp).mpr
    calc
      _≤2+(1-q a)*((n:ℝ)*Real.log m):=h
      _=_:=by field_simp <;> ring

/-- Exact Shannon dimension of the physical Cesaro law at every repeated
initial vertex, with both zero-projector sectors explicitly distinguished. -/
theorem shannon_dimension_exact [Nontrivial V] (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) :
    Tendsto (fun n:ℕ=>shannonRate B hB x n/Real.log (Fintype.card V:ℝ)) atTop
      (𝓝 (if weight B hB x<1 then 0 else
       (∫ g,entropy (positionLaw B hB x g) ∂μ hB.eigenvalues)/Real.log (Fintype.card V:ℝ))) := by
  by_cases h:weight B hB x<1
  · rw [if_pos h]
    simpa using (visible_shannon_rate B hB x h).div_const (Real.log (Fintype.card V:ℝ))
  · rw [if_neg h]
    have hw:=le_antisymm (weight_le_one B hB x) (le_of_not_gt h)
    exact (invisible_shannon_rate B hB x (invisible_of_weight_one B hB x hw)).div_const _


#print axioms priorType_continuous
#print axioms typeMass_mixture
#print axioms priorTypeEntropy_continuous
#print axioms priorCondEntropy_continuous
#print axioms integral_entropy_type_split
#print axioms mixture_entropy_type_split
#print axioms mixture_entropy_error
#print axioms invisible_shannon_rate
#print axioms entropy_point_upper
#print axioms shannonRate_nonneg
#print axioms visible_shannon_rate
#print axioms shannon_dimension_exact
end FractalShannon
