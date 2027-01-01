import FractalLatentHausdorffLower
import FractalLatentHausdorffBernoulli
import FractalSymbolicUpperEndpoint
import FractalLatentRange

/-! Actual Hausdorff spectrum: the reference Bernoulli probability gives a
full-measure empirical-typical set contained in the physical exponent level.
Uniform eventual estimates on a positive-measure subset give the mass-distribution
lower bound, matching the general physical upper bound. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set Metric FractalCylinder FractalEmpirical FractalEntropyFinite FractalSwitch
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 800000
namespace FractalLatent
local instance : MetricSpace Words := symbolicMetric

def physicalP (d:Fin 4) (n:ℕ) (w:Word n) := P (fun _=>d) w

lemma measurable_prefix_fun (n:ℕ) (f:Word n→ℝ) : Measurable (fun x:Words=>f (wordPrefix n x)) :=
  (measurable_of_countable f).comp (Measurable.of_eval fun _=>measurable_pi_apply _)

lemma levelSet_measurable (q:(n:ℕ)→Word n→ℝ) (a:ℝ):
    MeasurableSet (levelSet q a) := by
  unfold levelSet
  exact measurableSet_tendsto (𝓝 a) (fun n=>measurable_prefix_fun (n+1) (fun w=>localRate n (q (n+1) w)))

lemma light_measurable (ν:Measure Words) (n:ℕ) (b:ℝ):
    MeasurableSet {x:Words|ν (wordCyl (wordPrefix n x))≤((1/4:ℝ≥0∞)^n)^b} := by
  let S:Set (Word n):={w|ν (wordCyl w)≤((1/4:ℝ≥0∞)^n)^b}
  have hh:MeasurableSet S:=Set.toFinite _ |>.measurableSet
  exact hh.preimage (Measurable.of_eval fun _=>measurable_pi_apply _)

lemma light_of_rate {n:ℕ} (q:ℝ) (hq:0<q) (b:ℝ) (h:b≤localRate n q):
    ENNReal.ofReal q≤((1/4:ℝ≥0∞)^(n+1))^b := by
  let r:ℝ:=(1/4)^(n+1)
  have hr:0<r := by positivity
  have he:ENNReal.ofReal r=(1/4:ℝ≥0∞)^(n+1) := by
    unfold r
    rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [←he,ENNReal.ofReal_rpow_of_pos hr]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.log_le_log_iff hq (Real.rpow_pos_of_pos hr _)).mp
  rw [Real.log_rpow hr]
  have hlog:Real.log r= -((n:ℝ)+1)*Real.log 4 := by
    unfold r
    rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
    push_cast
    ring
  rw [hlog]
  have hden:0<((n:ℝ)+1)*Real.log 4:=by positivity
  have hh:= (le_div_iff₀ hden).mp h
  unfold localRate at h
  change b*((↑n+1)*Real.log 4)≤ -Real.log q at hh
  linarith

section IID
variable (p:Fin 4→ℝ) [IsProbabilityMeasure (atomLaw p)]

lemma iid_reference_rate (x:Words)
    (hf:∀ v,Tendsto (fun n:ℕ=>freq (wordPrefix n x) v) atTop (𝓝 (p v)))
    (hs:∀ i,0<p (x i)):
    Tendsto (fun n:ℕ=>localRate n (prob p (wordPrefix (n+1) x))) atTop
       (𝓝 (entropy p/Real.log 4)) := by
  have hlim:Tendsto (fun n:ℕ=>∑ v,freq (wordPrefix (n+1) x) v*Real.log (p v)) atTop (𝓝 (∑ v,p v*Real.log (p v))) :=
     tendsto_finsetSum _ (fun v _=>((hf v).comp (tendsto_add_atTop_nat 1)).mul_const _)
  have he: (∑ v,p v*Real.log (p v))= -entropy p := by
    unfold entropy
    simp_rw [Real.negMulLog_def,neg_mul,sum_neg_distrib,neg_neg]
  rw [he] at hlim
  have hlog:=Real.log_ne_zero_of_pos_of_ne_one (by norm_num:0<(4:ℝ)) (by norm_num: (4:ℝ)≠1)
  convert hlim.neg.div_const (Real.log 4) using 1
  · funext n
    unfold localRate
    have hh:Real.log (prob p (wordPrefix (n+1) x))=((n+1:ℕ):ℝ)*∑ v,freq (wordPrefix (n+1) x) v*Real.log (p v) :=
      prob_log_freq (Nat.succ_pos _) (wordPrefix (n+1) x) p (fun i=>hs i.1)
    rw [hh]
    push_cast
    have hn:((n:ℝ)+1)≠0:=by positivity
    field_simp
  · simp

lemma iid_eventual_small (hp:∀ i,0≤p i) (b:ℝ) (hb:b<entropy p/Real.log 4) :
    ∀ᵐ x ∂iidLaw p,∃ N,∀ n≥N,iidLaw p (wordCyl (wordPrefix n x))≤((1/4:ℝ≥0∞)^n)^b := by
  have hf:∀ᵐ x ∂iidLaw p,∀ v,Tendsto (fun n:ℕ=>freq (wordPrefix n x) v) atTop (𝓝 (p v)) :=
    ae_all_iff.mpr (fun v=>iid_freq_ae p v hp)
  filter_upwards [hf,iid_supported_ae p hp] with x hfreq hsupp
  have ht:=iid_reference_rate p x hfreq hsupp
  obtain ⟨N,hN⟩:=eventually_atTop.mp (ht.eventually (eventually_gt_nhds hb))
  refine ⟨N+1,fun n hn=>?_⟩
  obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩
  rw [iid_prefix_mass,←ENNReal.ofReal_prod_of_nonneg (fun i _=>hp (x i.1))]
  change ENNReal.ofReal (prob p (wordPrefix (m+1) x))≤_
  have hpw:0<prob p (wordPrefix (m+1) x):=prod_pos (fun i _=>hsupp i.1)
  exact light_of_rate _ hpw b (hN m (by omega)).le

end IID

theorem actual_level_lower_aux (d e:Fin 4) (he:e=d∨e=move false d) (z:Circle)
    (b:ℝ≥0) (hb:0<b) (hba:(b:ℝ)<entropy (latent e z)/Real.log 4):
    (b:ℝ≥0∞)≤dimH (levelSet (physicalP d) (entropy (latent e z)/Real.log 4)) := by
  let p:=latent e z
  letI:IsProbabilityMeasure (atomLaw p):=atomLaw_prob p (latent_nonneg e z) (latent_sum e z)
  let ν:=iidLaw p
  let L:=levelSet (physicalP d) (entropy p/Real.log 4)
  let A (N:ℕ):Set Words:=L∩{x|∀ n≥N,ν (wordCyl (wordPrefix n x))≤((1/4:ℝ≥0∞)^n)^(b:ℝ)}
  have hfreq:∀ᵐ x ∂ν,∀ v,Tendsto (fun n:ℕ=>freq (wordPrefix n x) v) atTop (𝓝 (p v)) :=
    ae_all_iff.mpr (fun v=>iid_freq_ae p v (latent_nonneg e z))
  have hlevel:∀ᵐ x ∂ν,x∈L := by
    filter_upwards [hfreq,iid_supported_ae p (latent_nonneg e z)] with x hf hs
    exact typical_local d e he z (fun n=>wordPrefix (n+1) x)
      (fun v=>(hf v).comp (tendsto_add_atTop_nat 1)) (fun n i=>hs i.1)
  have hall:∀ᵐ x ∂ν,x∈⋃ N,A N := by
    filter_upwards [hlevel,iid_eventual_small p (latent_nonneg e z) b hba] with x hL hx
    obtain ⟨N,hN⟩:=hx
    exact mem_iUnion.mpr ⟨N,hL,hN⟩
  have hA (N:ℕ):MeasurableSet (A N):=by
    unfold A
    apply (levelSet_measurable _ _).inter
    simpa only [Set.setOf_forall] using
      (MeasurableSet.iInter fun n:ℕ=> MeasurableSet.iInter fun (_:n≥N)=>light_measurable ν n b)
  have hmass:ν (⋃ N,A N)=1 := by
    simpa using (ae_mem_iff_measure_eq (MeasurableSet.iUnion hA).nullMeasurableSet).mp hall
  have hpos:ν (⋃ N,A N)≠0 := by rw [hmass]; norm_num
  obtain ⟨N,hN⟩:=exists_measure_pos_of_not_measure_iUnion_null hpos
  exact (cylinder_dimension_lower ν (A N) (hA N) hN.ne' b hb N
    (fun x hx n hn=>hx.2 n hn)).trans (dimH_mono (fun x hx=>hx.1))

theorem actual_level_lower (d e:Fin 4) (he:e=d∨e=move false d) (z:Circle):
    ENNReal.ofReal (entropy (latent e z)/Real.log 4)≤
       dimH (levelSet (physicalP d) (entropy (latent e z)/Real.log 4)) := by
  by_contra! h
  obtain ⟨r,hr1,hr2⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hr:0<r:=by exact ENNReal.coe_pos.mp (bot_le.trans_lt hr1)
  have hba:(r:ℝ)<entropy (latent e z)/Real.log 4:=ENNReal.coe_lt_ofReal.mp hr2
  exact not_lt_of_ge (actual_level_lower_aux d e he z r hr hba) hr1

theorem physical_hausdorff_spectrum (d:Fin 4) (a:ℝ) (ha:0≤a) (ha1:a≤1):
    dimH (levelSet (physicalP d) a)=ENNReal.ofReal a := by
  obtain ⟨z,hz⟩:=all_latent_dimensions d a ha ha1
  have hl:=actual_level_lower d d (Or.inl rfl) z
  rw [hz] at hl
  have hsum : ∀ n,∑ w:Word n,physicalP d n w=1 := by
    intro n
    have hi : @Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>propDecidable (a=b))
        inferInstance (fun _=>inferInstance) =
        @Pi.instFintype (Fin n) (fun _=>Fin 4) (instDecidableEqFin n)
        inferInstance (fun _=>inferInstance) := Subsingleton.elim _ _
    rw [←hi]
    exact P_sum (fun _:Fin n=>d)
  exact le_antisymm (levelSet_dim_upper (physicalP d)
    (fun n w=>P_positive (fun _=>d) w) hsum a ha) hl

theorem actual_level_nonempty (d:Fin 4) (a:ℝ) (ha:0≤a) (ha1:a≤1):
    (levelSet (physicalP d) a).Nonempty := by
  obtain ⟨z,hz⟩:=all_latent_dimensions d a ha ha1
  let p:=latent d z
  letI:IsProbabilityMeasure (atomLaw p):=atomLaw_prob p (latent_nonneg d z) (latent_sum d z)
  have hf:∀ᵐ x ∂iidLaw p,∀ v,Tendsto (fun n:ℕ=>freq (wordPrefix n x) v) atTop (𝓝 (p v)) :=
    ae_all_iff.mpr (fun v=>iid_freq_ae p v (latent_nonneg d z))
  have hh:∀ᵐ x ∂iidLaw p,x∈levelSet (physicalP d) a := by
    filter_upwards [hf,iid_supported_ae p (latent_nonneg d z)] with x hfreq hs
    rw [←hz]
    exact typical_local d d (Or.inl rfl) z (fun n=>wordPrefix (n+1) x)
      (fun v=>(hfreq v).comp (tendsto_add_atTop_nat 1)) (fun n i=>hs i.1)
  exact hh.exists

theorem physical_level_outside_empty (d:Fin 4) (a:ℝ) (ha:¬(0≤a ∧ a≤1)):
    levelSet (physicalP d) a=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact ha (global_local_range d (fun n=>wordPrefix (n+1) x) a hx)


#print axioms actual_level_lower
#print axioms physical_hausdorff_spectrum
#print axioms actual_level_nonempty
#print axioms physical_level_outside_empty
end FractalLatent
