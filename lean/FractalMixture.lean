import FractalTest
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity

/-! Finite reference-overlap bound for the actual common-prior mixture.
A measurable prior can be singular and need not have a density. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ENNReal
namespace FractalMixture
open FractalEmpirical FractalTest
variable {V K Ω:Type*} [Fintype V] [DecidableEq V] [Fintype K] [MeasurableSpace Ω]
variable (ν:Measure Ω) [IsProbabilityMeasure ν]

def mixture (p:Ω→V→ℝ) (w:K→V) : ℝ := ∫ ω,prob (p ω) w ∂ν
def mixMass (p:Ω→V→ℝ) (A:Set (K→V)) : ℝ := ∫ ω,mass (p ω) A ∂ν
def small (p:Ω→V→ℝ) (u:V→ℝ) (ε:ℝ) : Set Ω :=
  {ω | ∀ v, |p ω v-u v|<2*ε}
def overlap (p:Ω→V→ℝ) (u:V→ℝ) : ℝ :=
  ∑ w:K→V,min (mixture ν p w) (prob u w)

theorem measurable_prob (p:Ω→V→ℝ) (hm:∀ v, Measurable (fun ω=>p ω v))
    (w:K→V) : Measurable (fun ω=>prob (p ω) w) := by
  unfold prob
  have h (s:Finset K) : Measurable (fun ω=>∏ i∈s,p ω (w i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _:Ω=>(1:ℝ)))
    | insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hm (w i)).mul ih
  exact h univ

theorem prob_le_one (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1) (w:K→V) :
    prob p w≤1 := by
  unfold prob
  have hh (S:Finset K) : (∏ i∈S,p (w i))≤1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi]
      calc
        _≤p (w i)*1:=mul_le_mul_of_nonneg_left ih (hp _)
        _≤1:=by simpa using p_le_one p hp hs (w i)
  exact hh univ

variable (p:Ω→V→ℝ)
variable (hm:∀ v, Measurable (fun ω=>p ω v))
variable (hn:∀ ω v,0≤p ω v) (hs:∀ ω,∑ v,p ω v=1)
include hm hn hs

theorem integrable_prob (w:K→V) : Integrable (fun ω=>prob (p ω) w) ν := by
  apply Integrable.of_bound ((measurable_prob p hm w).aestronglyMeasurable) 1
  exact Eventually.of_forall (fun ω=>by
    rw [Real.norm_of_nonneg (prob_nonneg _ (hn ω) _)]
    exact prob_le_one _ (hn ω) (hs ω) _)

theorem integrable_mass (A:Set (K→V)) : Integrable (fun ω=>mass (p ω) A) ν := by
  unfold mass FractalEmpirical.expect
  apply integrable_finsetSum
  intro w hw
  exact (integrable_prob ν p hm hn hs w).mul_const _

theorem mixMass_sum (A:Set (K→V)) :
    mixMass ν p A=∑ w:K→V, if w∈A then mixture ν p w else 0 := by
  unfold mixMass mixture mass FractalEmpirical.expect
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro w hw
    by_cases h:w∈A <;> simp [h]
  · intro w hw
    exact (integrable_prob ν p hm hn hs w).mul_const _

omit hn hs in
theorem small_measurable (u:V→ℝ) (ε:ℝ) : MeasurableSet (small p u ε) := by
  have h : small p u ε = ⋂ v:V,{ω | |p ω v-u v|<2*ε} := by
    ext ω
    simp [small]
  rw [h]
  apply MeasurableSet.iInter
  intro v
  have hv : Measurable (fun ω=>p ω v-u v) := (hm v).sub measurable_const
  exact measurableSet_lt (continuous_abs.measurable.comp hv) measurable_const

omit hm hs in
theorem mixture_nonneg (w:K→V) : 0≤mixture ν p w :=
  integral_nonneg (fun ω=>prob_nonneg _ (hn ω) _)

theorem mixture_sum_one : (∑ w:K→V,mixture ν p w)=1 := by
  unfold mixture
  rw [←integral_finsetSum]
  · have ho (ω:Ω) : (∑ w:K→V, prob (p ω) w)=1 := by
      simpa [FractalEmpirical.expect] using FractalEmpirical.expect_one (K:=K) (p ω) (hs ω)
    simp_rw [ho]
    simp
  · intro w hw
    exact integrable_prob ν p hm hn hs w

/-- The overlap is bounded by the sum of the two testing errors. -/
theorem overlap_test (u:V→ℝ) (A:Set (K→V)) :
    overlap (K:=K) ν p u≤mixMass ν p A+mass u Aᶜ := by
  rw [mixMass_sum ν p hm hn hs]
  unfold overlap mass FractalEmpirical.expect
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hw
  by_cases h:w∈A
  · simp [h,min_le_left]
  · simp [h,min_le_right]

theorem inside_mixture_bound (u:V→ℝ) (hk:Fintype.card K≠0) (ε:ℝ) (hε:0<ε) :
    mixMass (K:=K) ν p (near u ε) ≤ ν.real (small p u ε)+
      1/((Fintype.card K:ℝ)*ε^2) := by
  let c:ℝ:=1/((Fintype.card K:ℝ)*ε^2)
  let A:=small p u ε
  have hc:0≤c := by dsimp [c]; positivity
  have hAm : MeasurableSet A:=small_measurable p hm u ε
  have hi : Integrable (fun ω=>A.indicator (fun _=> (1:ℝ)) ω) ν :=
    (integrable_const 1).indicator hAm
  have hmono (ω:Ω) : mass (K:=K) (p ω) (near u ε)≤A.indicator (fun _=> (1:ℝ)) ω+c := by
    by_cases h:ω∈A
    · rw [Set.indicator_of_mem h]
      exact (mass_le_one _ (hn ω) (hs ω) _).trans (by linarith)
    · rw [Set.indicator_of_notMem h,zero_add]
      have hsep : ∃ v,2*ε≤|p ω v-u v| := by simpa [A,small,not_forall,not_lt] using h
      exact separated_inside_bound (p ω) u (hn ω) (hs ω) hk ε hε hsep
  unfold mixMass
  calc
    _ ≤ ∫ ω,A.indicator (fun _=> (1:ℝ)) ω+c ∂ν :=
      integral_mono (integrable_mass ν p hm hn hs _) (hi.add (integrable_const c)) hmono
    _ = _ := by
      rw [integral_add hi (integrable_const c),integral_indicator_const 1 hAm]
      simp [A,c]

/-- Quantitative arbitrary-prior bound for all finite slot counts. -/
theorem overlap_bound (u:V→ℝ) (hu:∀ v,0≤u v) (hu1:∑ v,u v=1)
    (hk:Fintype.card K≠0) (ε:ℝ) (hε:0<ε) :
    overlap (K:=K) ν p u ≤ ν.real (small p u ε)+
      ((Fintype.card V:ℝ)+1)/((Fintype.card K:ℝ)*ε^2) := by
  calc
    _≤_:=overlap_test ν p hm hn hs u (near u ε)
    _≤_:=add_le_add (inside_mixture_bound ν p hm hn hs u hk ε hε)
      (target_exterior_bound u hu hu1 hk ε hε)
    _=_:=by ring

#print axioms measurable_prob
#print axioms integrable_prob
#print axioms integrable_mass
#print axioms mixMass_sum
#print axioms small_measurable
#print axioms mixture_sum_one
#print axioms overlap_test
#print axioms inside_mixture_bound
#print axioms overlap_bound
end FractalMixture
