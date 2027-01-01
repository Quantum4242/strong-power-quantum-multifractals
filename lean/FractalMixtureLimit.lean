import FractalMixture
import Mathlib.MeasureTheory.Measure.Continuity

/-! Actual total-variation singularity of a product-law mixture against a
fixed reference: conditional only on the absence of a prior atom at the
target. This applies to arbitrary singular priors, not just smooth ones. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ENNReal
namespace FractalMixtureLimit
open FractalMixture FractalEmpirical FractalTest
variable {V Ω:Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
variable (ν:Measure Ω) [IsProbabilityMeasure ν]
variable (p:Ω→V→ℝ) (hm:∀ v,Measurable (fun ω=>p ω v))
variable (u:V→ℝ)

def radius (n:ℕ) : ℝ := 1/((n:ℝ)+1)

theorem radius_pos (n:ℕ) : 0<radius n := by unfold radius; positivity
theorem radius_anti : Antitone radius := by
  intro i j h
  unfold radius
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

theorem small_anti : Antitone (fun n=>small p u (radius n)) := by
  intro i j hij ω hw v
  exact (hw v).trans_le (mul_le_mul_of_nonneg_left (radius_anti hij) (by norm_num))

theorem small_iInter :
    (⋂ n:ℕ, small p u (radius n))={ω | p ω=u} := by
  ext ω
  constructor
  · intro hw
    funext v
    by_contra! h
    have hd : 0 < |p ω v-u v| := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨n,hn⟩ := exists_nat_gt (2 / |p ω v-u v|)
    have hh : |p ω v-u v|<2*radius n := (Set.mem_iInter.mp hw n) v
    unfold radius at hh
    have hn' := (div_lt_iff₀ hd).mp hn
    have hn'' : 2 < ((n:ℝ)+1)*|p ω v-u v| := by nlinarith
    have hh' : |p ω v-u v|<2/((n:ℝ)+1) := by simpa [div_eq_mul_inv] using hh
    have hx := (lt_div_iff₀ (show 0<(n:ℝ)+1 by positivity)).mp hh'
    nlinarith
  · intro h
    apply Set.mem_iInter.mpr
    intro n v
    change |p ω v-u v|<2*radius n
    rw [h,sub_self,abs_zero]
    exact mul_pos (by norm_num) (radius_pos n)

include hm in
theorem small_mass_zero (h0:ν {ω | p ω=u}=0) :
    Tendsto (fun n:ℕ=>ν.real (small p u (radius n))) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop (μ:=ν)
    (fun n=>(small_measurable p hm u (radius n)).nullMeasurableSet)
    (small_anti p u) ⟨0,measure_ne_top ν _⟩
  rw [small_iInter p u,h0] at ht
  exact (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞)≠∞)).comp ht

variable (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
include hm hn hs

/-- The full asymptotic overlap vanishes. There is no prescribed rate and
no density assumption on the common phase prior. -/
theorem overlap_tends_zero (hu:∀ v,0≤u v) (hu1:∑ v,u v=1)
    (h0:ν {ω | p ω=u}=0) :
    Tendsto (fun n:ℕ=>overlap (K:=Fin (n+1)) ν p u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hsmall := (Metric.tendsto_nhds.mp (small_mass_zero ν p hm u h0)) (δ/2) (by linarith)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hsmall
  let ε:=radius k
  have hε:0<ε:=radius_pos k
  have hprior : ν.real (small p u ε)<δ/2 := by
    have he := hk k le_rfl
    rw [Real.dist_eq,sub_zero] at he
    exact (le_abs_self _).trans_lt he
  obtain ⟨N,hN⟩ := exists_nat_gt (2*((Fintype.card V:ℝ)+1)/(δ*ε^2))
  filter_upwards [eventually_ge_atTop N] with n hn'
  have hcard : Fintype.card (Fin (n+1))≠0 := by simp
  have hb := overlap_bound (K:=Fin (n+1)) ν p hm hn hs u hu hu1 hcard ε hε
  have ht : ((Fintype.card V:ℝ)+1)/((Fintype.card (Fin (n+1)):ℝ)*ε^2)<δ/2 := by
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    have hden : 0<δ*ε^2 := by positivity
    have hN' := (div_lt_iff₀ hden).mp hN
    have hnReal : (N:ℝ)≤n := by exact_mod_cast hn'
    have hN'' : 2*((Fintype.card V:ℝ)+1)<((n:ℝ)+1)*(δ*ε^2) := by
      calc
        _ < (N:ℝ)*(δ*ε^2) := hN'
        _ ≤ (n:ℝ)*(δ*ε^2) := mul_le_mul_of_nonneg_right hnReal hden.le
        _ < _ := by nlinarith
    apply (div_lt_iff₀ (by positivity : 0<((n:ℝ)+1)*ε^2)).mpr
    linarith
  have hnonneg : 0≤overlap (K:=Fin (n+1)) ν p u := by
    unfold overlap
    exact Finset.sum_nonneg (fun _ _=>le_min (mixture_nonneg ν p hn _) (prob_nonneg u hu _))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnonneg]
  linarith

def totalVariation {K:Type*} [Fintype K] (R S:(K→V)→ℝ) : ℝ :=
    (∑ w,|R w-S w|)/2

theorem overlap_tv {K:Type*} [Fintype K] (hu1:∑ v,u v=1) :
    totalVariation (K:=K) (mixture ν p) (prob u)=1-overlap (K:=K) ν p u := by
  have hR := mixture_sum_one (K:=K) ν p hm hn hs
  have hU : (∑ w:K→V,prob u w)=1 := by
    simpa [FractalEmpirical.expect] using expect_one (K:=K) u hu1
  have hterm (w:K→V) : |mixture ν p w-prob u w|=
      mixture ν p w+prob u w-2*min (mixture ν p w) (prob u w) := by
    rcases le_total (mixture ν p w) (prob u w) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  unfold totalVariation overlap
  simp_rw [hterm,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [hR,hU]
  ring

theorem tv_tends_one (hu:∀ v,0≤u v) (hu1:∑ v,u v=1)
    (h0:ν {ω|p ω=u}=0) :
    Tendsto (fun n:ℕ=>totalVariation (K:=Fin (n+1)) (mixture ν p) (prob u))
      atTop (𝓝 1) := by
  simp_rw [overlap_tv ν p hm u hn hs hu1]
  simpa using (tendsto_const_nhds.sub (overlap_tends_zero ν p hm u hn hs hu hu1 h0):
    Tendsto (fun n:ℕ=>(1:ℝ)-overlap (K:=Fin (n+1)) ν p u) atTop (𝓝 (1-0)))

#print axioms radius_anti
#print axioms small_iInter
#print axioms small_mass_zero
#print axioms overlap_tends_zero
#print axioms overlap_tv
#print axioms tv_tends_one
end FractalMixtureLimit
