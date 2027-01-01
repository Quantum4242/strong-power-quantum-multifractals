import FractalTimeEmpiricalApprox
import FractalTimeEmpiricalMoments
import FractalTypes

/-! Convergence against all continuous tests on the finite-dimensional
empirical simplex, from finite word moments and the uniform Bernstein
approximation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ENNReal
namespace FractalTimeGrouping
open FractalEmpirical
variable {V Ω:Type*} [Fintype V] [DecidableEq V]
variable [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

lemma empirical_sum_one {n:ℕ} (w:Fin n→V) (hn:0<n) : ∑ v,empirical v w=1 := by
  unfold empirical
  rw [←sum_div,sum_comm]
  have hi (i:Fin n):∑ v:V,indicator v (w i)=1:=by
    rw [sum_eq_single (w i)]
    · simp [indicator]
    · intro b _ hb; simp [indicator,Ne.symm hb]
    · simp
  simp_rw [hi]
  simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']

def empiricalTest (Q:(n:ℕ)→(Fin n→V)→ℝ) (F:(V→ℝ)→ℝ) (n:ℕ):ℝ :=
  ∑ w:Fin n→V,Q n w*F (fun v=>empirical v w)

theorem empirical_bernstein_limit (ν:Measure Ω) [IsProbabilityMeasure ν]
    (p:Ω→V→ℝ) (hp:Continuous p) (Q:(n:ℕ)→(Fin n→V)→ℝ) (α:ℝ)
    (hMoment:∀ (m:ℕ) (a:Fin m→V),
      Tendsto (fun n=>∑ w:Fin n→V,Q n w*prob (fun v=>empirical v w) a)
        atTop (𝓝 (α*∫ g,prob (p g) a ∂ν)))
    (F:(V→ℝ)→ℝ) (m:ℕ) :
    Tendsto (empiricalTest Q (bernstein F m)) atTop
      (𝓝 (α*∫ g,bernstein F m (p g) ∂ν)) := by
  have ht := tendsto_finsetSum (s:=(univ:Finset (Fin m→V)))
    (fun a _=>(hMoment m a).mul_const (F (fun v=>empirical v a)))
  have he : (∑ a:Fin m→V, (α*∫ g,prob (p g) a ∂ν)*F (fun v=>empirical v a)) =
        α*∫ g,bernstein F m (p g) ∂ν := by
    unfold bernstein
    rw [integral_finsetSum _]
    · simp_rw [integral_mul_const,mul_sum]
      exact sum_congr rfl (fun _ _=>by ring)
    · intro a _
      apply Continuous.integrable_of_hasCompactSupport
      · apply Continuous.mul
        · change Continuous (fun g:Ω=>∏ i:Fin m,p g (a i))
          fun_prop
        · exact continuous_const
      · exact HasCompactSupport.of_compactSpace _
  rw [he] at ht
  apply ht.congr
  intro n
  unfold empiricalTest bernstein
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  exact sum_congr rfl (fun _ _=>by ring)

lemma empirical_approx_test (Q:(n:ℕ)→(Fin n→V)→ℝ)
    (hQ:∀ n w,0≤Q n w) (hQ1:∀ n,∑ w,Q n w≤1)
    (F G:(V→ℝ)→ℝ) (ε:ℝ) (hε:0≤ε)
    (hFG:∀ p:V→ℝ,(∀ v,0≤p v)→(∑ v,p v=1)→|F p-G p|≤ε) (n:ℕ) (hn:0<n):
    |empiricalTest Q F n-empiricalTest Q G n|≤ε := by
  unfold empiricalTest
  rw [←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul,abs_of_nonneg (hQ _ _)]
  apply le_trans (sum_le_sum fun w _=>mul_le_mul_of_nonneg_left
    (hFG _ (fun _=>empirical_nonneg' _ _) (empirical_sum_one w hn)) (hQ n w))
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right (hQ1 n) hε).trans_eq (one_mul ε)

theorem empirical_continuous_test_limit (ν:Measure Ω) [IsProbabilityMeasure ν]
    (p:Ω→V→ℝ) (hp:Continuous p) (hn:∀ g v,0≤p g v) (hs:∀ g,∑ v,p g v=1)
    (Q:(n:ℕ)→(Fin n→V)→ℝ) (hQ:∀ n w,0≤Q n w)
    (hQ1:∀ n,∑ w,Q n w≤1) (α:ℝ) (hα:0≤α) (hα1:α≤1)
    (hMoment:∀ (m:ℕ) (a:Fin m→V),
      Tendsto (fun n=>∑ w:Fin n→V,Q n w*prob (fun v=>empirical v w) a)
        atTop (𝓝 (α*∫ g,prob (p g) a ∂ν)))
    (F:(V→ℝ)→ℝ) (hF:Continuous F) :
    Tendsto (empiricalTest Q F) atTop (𝓝 (α*∫ g,F (p g) ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm,huniform⟩:=bernstein_uniform F hF (ε/4) (by positivity)
  let G:=bernstein F m
  have hG:Continuous G:=bernstein_cont F m
  have ht:=empirical_bernstein_limit ν p hp Q α hMoment F m
  have hI (f:(V→ℝ)→ℝ) (hf:Continuous f):Integrable (fun g=>f (p g)) ν :=
    (hf.comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : |(∫ g,G (p g) ∂ν)-(∫ g,F (p g) ∂ν)|≤ε/4 := by
    rw [←integral_sub (hI G hG) (hI F hF)]
    have hle : ∀ g,‖G (p g)-F (p g)‖≤ε/4:=by
      intro g
      simpa only [Real.norm_eq_abs] using huniform _ (hn g) (hs g)
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    exact (integral_mono_of_nonneg (Eventually.of_forall fun g=>norm_nonneg _) (integrable_const (ε/4))
      (Eventually.of_forall hle)).trans_eq (by simp)
  have hI' : |α*(∫ g,G (p g) ∂ν)-α*(∫ g,F (p g) ∂ν)|≤ε/4 := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left hi hα).trans (mul_le_of_le_one_left (by positivity) hα1)
  have hevent:=Metric.tendsto_nhds.mp ht (ε/4) (by positivity)
  filter_upwards [eventually_gt_atTop 0,hevent] with n hn' htn
  have ha:=empirical_approx_test Q hQ hQ1 F G (ε/4) (by positivity)
    (fun p hp hs=>by simpa only [abs_sub_comm,G] using huniform p hp hs) n hn'
  change dist (empiricalTest Q F n) (α*∫ g,F (p g) ∂ν)<ε
  rw [Real.dist_eq] at htn ⊢
  have htriangle := abs_sub_le (empiricalTest Q F n) (empiricalTest Q G n) (α*∫ g,F (p g) ∂ν)
  have htriangle' := abs_sub_le (empiricalTest Q G n) (α*∫ g,G (p g) ∂ν) (α*∫ g,F (p g) ∂ν)
  linarith

#print axioms empirical_bernstein_limit
#print axioms empirical_continuous_test_limit
end FractalTimeGrouping
