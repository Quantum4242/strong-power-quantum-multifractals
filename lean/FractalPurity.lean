import FractalCesaro
import Mathlib.Analysis.Matrix.Normed

/-! For a product-energy bipartite coefficient matrix, the actual reduced
density matrix purity has the factored quartic phases. Its Cesàro
limit uses only the proved physical scalar averaging kernel. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalPurity
set_option maxHeartbeats 1000000
open FractalCesaro
variable {S R:Type*} [Fintype S] [Fintype R]

def weights (a:S→ℂ) (i:S) : ℂ := a i*conj (a i)
def coeffMat (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) : Matrix S R ℂ :=
  fun i j => a i*b j*phase (E i*F j) t

def reduced (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) : Matrix S S ℂ :=
  coeffMat E F a b t * (coeffMat E F a b t)ᴴ

theorem reduced_entry (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) (i i':S) :
    reduced E F a b t i i' = (a i*conj (a i')) * amplitude
        (fun j => (E i-E i')*F j) (weights b) t := by
  unfold reduced amplitude
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [coeffMat,Matrix.conjTranspose_apply,Complex.star_def,map_mul,weights]
  rw [show a i * b j * phase (E i*F j) t *
       (conj (a i')*conj (b j)*conj (phase (E i'*F j) t)) =
        (a i*conj (a i'))*((b j*conj (b j))*(phase (E i*F j) t*conj (phase (E i'*F j) t))) by ring,
      phase_sub, ←sub_mul]

def purity (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) : ℂ :=
  ∑ i, ∑ i', (Complex.normSq (reduced E F a b t i i'):ℂ)

theorem purity_expansion (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) :
    purity E F a b t =
      ∑ i, ∑ i', weights a i*weights a i' *
        ∑ j, ∑ j', weights b j*weights b j'*
          phase ((E i-E i')*(F j-F j')) t := by
  unfold purity
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro i' hi'
  have hA : (Complex.normSq (a i*conj (a i')):ℂ) = weights a i*weights a i' := by
    rw [← Complex.mul_conj]
    simp only [weights,map_mul,starRingEnd_self_apply]
    ring
  rw [reduced_entry,Complex.normSq_mul,Complex.ofReal_mul,amplitude_sq,hA]
  apply congrArg (fun v:ℂ => weights a i*weights a i'*v)
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro j' hj'
  rw [coeff,show (E i-E i')*F j-(E i-E i')*F j' =
    (E i-E i')*(F j-F j') by ring]
  simp only [weights,map_mul,starRingEnd_self_apply]
  ring

def total (a:S→ℂ) : ℂ := ∑ i, weights a i
def collisionWeight (E:S→ℝ) (a:S→ℂ) : ℂ :=
  ∑ i, ∑ i', if E i=E i' then weights a i*weights a i' else 0

theorem avg_constMul (c:ℂ) (f:ℝ→ℂ) (T:ℝ) :
    avg (fun t=>c*f t) T=c*avg f T := by
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem avg_sum {I:Type*} [Fintype I] (f:I→ℝ→ℂ)
    (hc:∀ i,Continuous (f i)) (T:ℝ) :
    avg (fun t=>∑ i,f i t) T=∑ i,avg (f i) T := by
  classical
  unfold avg
  rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
  intro i hi
  exact (hc i).intervalIntegrable _ _

theorem purity_limit (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) :
    Tendsto (fun T:ℝ => avg (purity E F a b) T) atTop
      (𝓝 (∑ i, ∑ i', weights a i*weights a i'*
        ∑ j, ∑ j', if E i=E i' ∨ F j=F j' then weights b j*weights b j' else 0)) := by
  classical
  have he (T:ℝ) : avg (purity E F a b) T =
      ∑ i,∑ i',weights a i*weights a i'*
        ∑ j,∑ j',weights b j*weights b j'*
        avg (phase ((E i-E i')*(F j-F j'))) T := by
    have hfun : purity E F a b = fun t => ∑ i,∑ i',weights a i*weights a i'*
        ∑ j,∑ j',weights b j*weights b j'*phase ((E i-E i')*(F j-F j')) t :=
      funext (purity_expansion E F a b)
    rw [hfun]
    rw [avg_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [avg_sum]
      · apply Finset.sum_congr rfl
        intro i' hi'
        rw [avg_constMul,avg_sum]
        · congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [avg_sum]
          · simp only [avg_constMul]
          · intro j'
            exact continuous_const.mul (continuous_phase _)
        · intro j
          exact continuous_finsetSum _ (fun j' _ => continuous_const.mul (continuous_phase _))
      · intro i'
        exact continuous_const.mul (continuous_finsetSum _ (fun j _ =>
          continuous_finsetSum _ (fun j' _ => continuous_const.mul (continuous_phase _))))
    · intro i
      exact continuous_finsetSum _ (fun i' _ => continuous_const.mul
        (continuous_finsetSum _ (fun j _ => continuous_finsetSum _ (fun j' _ => continuous_const.mul (continuous_phase _)))))
  have h (i i':S) (j j':R) : Tendsto (fun T:ℝ =>
       weights b j*weights b j'*avg (phase ((E i-E i')*(F j-F j'))) T) atTop
       (𝓝 (if E i=E i' ∨ F j=F j' then weights b j*weights b j' else 0)) := by
    simpa [mul_eq_zero,sub_eq_zero,mul_ite] using
      (filter_limit ((E i-E i')*(F j-F j'))).const_mul (weights b j*weights b j')
  simp_rw [he]
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun i' _ =>
    (tendsto_finsetSum _ (fun j _ => tendsto_finsetSum _ (fun j' _ => h i i' j j'))).const_mul _))

theorem purity_collision_value (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (ha:total a=1) (hb:total b=1) :
    (∑ i, ∑ i', weights a i*weights a i'*
        ∑ j, ∑ j', if E i=E i' ∨ F j=F j' then weights b j*weights b j' else 0) =
      collisionWeight E a + collisionWeight F b -
        collisionWeight E a*collisionWeight F b := by
  have hall (c:S→ℂ) : (∑ i,∑ i',weights c i*weights c i')=(total c)^2 := by
    unfold total
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hboth : (∑ j:R,∑ j':R,weights b j*weights b j')=(total b)^2 := by
    unfold total
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hinner (i i':S) : (∑ j,∑ j',if E i=E i' ∨ F j=F j' then weights b j*weights b j' else 0) =
      (if E i=E i' then 1 else collisionWeight F b) := by
    by_cases h:E i=E i'
    · simp only [h,or_true,true_or,if_true,hboth,hb,one_pow]
    · simp [h,collisionWeight]
  simp_rw [hinner]
  have h (i i':S) : weights a i*weights a i'*(if E i=E i' then 1 else collisionWeight F b) =
      (if E i=E i' then weights a i*weights a i' else 0) +
      weights a i*weights a i'*collisionWeight F b -
      (if E i=E i' then weights a i*weights a i' else 0)*collisionWeight F b := by
    by_cases he:E i=E i' <;> simp [he]
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [hall,ha,one_pow,one_mul]
  rfl

theorem purity_cesaro (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (ha:total a=1) (hb:total b=1) :
    Tendsto (fun T:ℝ => avg (purity E F a b) T) atTop
      (𝓝 (collisionWeight E a+collisionWeight F b-collisionWeight E a*collisionWeight F b)) := by
  rw [←purity_collision_value E F a b ha hb]
  exact purity_limit E F a b

#print axioms reduced_entry
#print axioms purity_expansion
#print axioms purity_limit
#print axioms purity_collision_value
#print axioms purity_cesaro
end FractalPurity
