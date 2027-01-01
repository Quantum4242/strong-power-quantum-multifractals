import FractalReturnRate

/-! Exact type counting: the probability of a repeated local law depends
only on its histogram. This polynomial partition works for singular
continuous priors and does not discretize their geometry. -/
noncomputable section
open Finset Classical Filter MeasureTheory Set
open scoped BigOperators Topology Matrix ComplexConjugate ENNReal
namespace FractalTypes
open FractalEmpirical
variable {V:Type*} [Fintype V] [DecidableEq V]

def histogram {n:ℕ} (w:Fin n→V) : V→Fin (n+1) :=
    fun v=>⟨(univ.filter fun i=>w i=v).card,
      Nat.lt_succ_of_le (by simpa using Finset.card_filter_le univ (fun i=>w i=v))⟩

theorem prob_histogram {n:ℕ} (p:V→ℝ) (w:Fin n→V) :
    prob p w=∏ v,p v^(histogram w v).val := by
  unfold prob histogram
  rw [←Finset.prod_fiberwise' univ w p]
  simp only [prod_const]

theorem prob_equal_histogram {n:ℕ} (p:V→ℝ) (w z:Fin n→V) (h:histogram w=histogram z) :
    prob p w=prob p z := by rw [prob_histogram,prob_histogram,h]

theorem power_sum_product (p:V→ℝ) (hp:∀ v,0≤p v) (α:ℝ) (n:ℕ) :
    ∑ w:Fin n→V, (prob p w)^α=(∑ v,(p v)^α)^n := by
  have h (w:Fin n→V) : (prob p w)^α=∏ i,(p (w i))^α := by
    unfold prob
    have hh (s:Finset (Fin n)) : (∏ i∈s,p (w i))^α=∏ i∈s,(p (w i))^α := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi,Finset.prod_insert hi,Real.mul_rpow (hp _) (prod_nonneg fun _ _=>hp _),ih]
    exact hh univ
  simp_rw [h]
  calc
    _=∏ _:Fin n,∑ v:V,(p v)^α := (Fintype.prod_sum (fun (_:Fin n) v=>(p v)^α)).symm
    _=_:=by simp

theorem rpow_add_upper (α a b:ℝ) (hα:0<α) (hα1:α<1) (ha:0≤a) (hb:0≤b) :
    (a+b)^α≤a^α+b^α := by
  by_cases h:a+b=0
  · have ha0:a=0:=by linarith
    have hb0:b=0:=by linarith
    simp [ha0,hb0,Real.zero_rpow (ne_of_gt hα)]
  have hc:0<a+b:=lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have ha' : a/(a+b)≤(a/(a+b))^α := by
    have hh:=Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ha hc.le)
      (div_le_one_of_le₀ (by linarith) hc.le) hα.le hα1.le
    simpa only [Real.rpow_one] using hh
  have hb' : b/(a+b)≤(b/(a+b))^α := by
    have hh:=Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hc.le)
      (div_le_one_of_le₀ (by linarith) hc.le) hα.le hα1.le
    simpa only [Real.rpow_one] using hh
  rw [Real.div_rpow ha hc.le] at ha'
  rw [Real.div_rpow hb hc.le] at hb'
  have hsum:a/(a+b)+b/(a+b)=1:=by rw [←add_div,div_self h]
  have hineq : 1≤(a^α+b^α)/(a+b)^α := by
    rw [add_div]
    linarith
  simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hc _)).mp hineq

section Mixture
variable {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
variable [MeasurableSpace Ω] [BorelSpace Ω]
variable (ν:Measure Ω) [IsProbabilityMeasure ν]
variable (p:Ω→V→ℝ)
variable (hp:∀ g v,0≤p g v) (hc:∀ v,Continuous (fun g=>p g v))

def pressure (α:ℝ) (g:Ω) : ℝ := ∑ v,(p g v)^α

include hc
theorem pressure_continuous (α:ℝ) (hα:0<α) : Continuous (pressure p α) := by
  unfold pressure
  exact continuous_finsetSum _ (fun v _=>(hc v).rpow_const (fun _=>Or.inr hα.le))

theorem exists_pressure_max (α:ℝ) (hα:0<α) :
    ∃ g₀:Ω,∀ g:Ω,pressure p α g≤pressure p α g₀ := by
  obtain ⟨g,hg,hm⟩:=isCompact_univ.exists_isMaxOn univ_nonempty
    (pressure_continuous p hc α hα).continuousOn
  exact ⟨g,fun g'=>hm (mem_univ g')⟩

def priorWord {n:ℕ} (w:Fin n→V) (g:Ω) : ℝ := prob (p g) w

theorem priorWord_continuous {n:ℕ} (w:Fin n→V) : Continuous (priorWord p w) := by
  unfold priorWord prob
  exact continuous_finsetProd _ (fun i _=>hc (w i))

theorem priorWord_integrable {n:ℕ} (w:Fin n→V) : Integrable (priorWord p w) ν :=
  (priorWord_continuous p hc w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit hc in
include hp in
theorem mixture_nonneg_general {n:ℕ} (w:Fin n→V) : 0≤FractalMixture.mixture ν p w :=
  integral_nonneg (fun g=>prob_nonneg (p g) (hp g) w)

theorem mixture_le_max {n:ℕ} (w:Fin n→V) :
    ∃ g₀:Ω,FractalMixture.mixture ν p w≤prob (p g₀) w := by
  obtain ⟨g,hg,hm⟩:=isCompact_univ.exists_isMaxOn univ_nonempty
    (priorWord_continuous p hc w).continuousOn
  refine ⟨g,?_⟩
  have he:=integral_mono (priorWord_integrable ν p hc w) (integrable_const (prob (p g) w))
    (fun ω=>hm (mem_univ ω))
  simpa [FractalMixture.mixture,priorWord] using he

include hp in
/-- An arbitrary compact prior needs only polynomially many histogram
classes to control its α-moment, despite the exponential word space. -/
theorem mixture_power_upper (α:ℝ) (hα:0<α) (g₀:Ω) (hmax:∀ g,pressure p α g≤pressure p α g₀)
    (n:ℕ) :
    ∑ w:Fin n→V,(FractalMixture.mixture ν p w)^α ≤
      ((n+1:ℕ):ℝ)^Fintype.card V*(pressure p α g₀)^n := by
  classical
  have hclass (t:V→Fin (n+1)) :
      ∑ w∈univ.filter (fun w:Fin n→V=>histogram w=t),(FractalMixture.mixture ν p w)^α ≤
        (pressure p α g₀)^n := by
    by_cases h:(univ.filter (fun w:Fin n→V=>histogram w=t)).Nonempty
    · obtain ⟨w,hw⟩:=h
      obtain ⟨g,hg⟩:=mixture_le_max ν p hc w
      have hprob (z:Fin n→V) (hz:z∈univ.filter (fun w=>histogram w=t)) :
          FractalMixture.mixture ν p z≤prob (p g) z := by
        have he:histogram z=histogram w:=(mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
        have hh (ω:Ω):prob (p ω) z=prob (p ω) w:=prob_equal_histogram (p ω) z w he
        unfold FractalMixture.mixture at *
        simp_rw [hh]
        exact hg
      calc
        _≤∑ z∈univ.filter (fun w=>histogram w=t),(prob (p g) z)^α :=
          Finset.sum_le_sum (fun z hz=>Real.rpow_le_rpow (mixture_nonneg_general ν p hp z) (hprob z hz) hα.le)
        _≤∑ z:Fin n→V,(prob (p g) z)^α:=Finset.sum_le_sum_of_subset_of_nonneg
          (subset_univ _) (fun z _ _=>Real.rpow_nonneg (prob_nonneg (p g) (hp g) z) _)
        _=(pressure p α g)^n:=power_sum_product (p g) (hp g) α n
        _≤_:=(pow_le_pow_left₀ (sum_nonneg fun v _=>Real.rpow_nonneg (hp g v) _) (hmax g) n)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty]
      exact pow_nonneg (sum_nonneg fun v _=>Real.rpow_nonneg (hp g₀ v) _) n
  rw [←Finset.sum_fiberwise univ histogram (fun w:Fin n→V=>(FractalMixture.mixture ν p w)^α)]
  calc
    _≤∑ t:V→Fin (n+1),(pressure p α g₀)^n:=sum_le_sum fun t _=>hclass t
    _=_:=by simp [Fintype.card_pi]

end Mixture

#print axioms prob_histogram
#print axioms prob_equal_histogram
#print axioms power_sum_product
#print axioms rpow_add_upper
#print axioms pressure_continuous
#print axioms exists_pressure_max
#print axioms priorWord_continuous
#print axioms priorWord_integrable
#print axioms mixture_nonneg_general
#print axioms mixture_le_max
#print axioms mixture_power_upper
end FractalTypes
