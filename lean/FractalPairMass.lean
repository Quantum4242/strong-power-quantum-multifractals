import FractalFourModes

noncomputable section
open Classical Finset Filter CyclePilotMatrix FractalProduct FractalPhysical
open FractalC4Gap FractalCesaro FractalRowLimit MeasureTheory
open scoped Topology ComplexConjugate
namespace FractalSwitch
variable {K : Type*} [Fintype K]
def base : Matrix (Fin 4) (Fin 4) ℂ := 1+cycle4Adj
lemma base_herm : base.IsHermitian := by
  ext i j
  simp [base,cycle4Adj,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm,or_comm]

omit [Fintype K] in
lemma move_inv (d : K → Bool) : Function.Involutive (moveWord d) := by
  have h : ∀ b i, move b (move b i) = i := by decide
  intro x
  exact funext fun i => h _ _

omit [Fintype K] in
lemma move_ne (d : K → Bool) (j : K) (x : K → Fin 4) : x ≠ moveWord d x := by
  have h : ∀ b i, i ≠ move b i := by decide
  intro e
  exact h (d j) (x j) (congrFun e j)

lemma move_base (b : Bool) (i j : Fin 4) : base (move b i) (move b j) = base i j := by
  cases b <;> fin_cases i <;> fin_cases j <;> norm_num [base,cycle4Adj,Matrix.one_apply,move]

theorem comm_matching (d : K → Bool) :
    Commute (strongAdj (K:=K) base) (matching d) := by
  have he (x y : K → Fin 4) : moveWord d x = y ↔ x = moveWord d y := (move_inv d).eq_iff
  show strongAdj base * matching d = matching d * strongAdj base
  ext x y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [matching,ite_mul,zero_mul,one_mul,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  simp_rw [he]
  rw [Finset.sum_ite_eq',ite_eq_left (mem_univ _)]
  simp only [strongAdj,Matrix.sub_apply,Matrix.one_apply,he]
  congr 1
  apply prod_congr rfl
  intro i _
  exact (move_base (d i) (x i) (move (d i) (y i))).symm.trans (by
    have h : ∀ b k, move b (move b k) = k := by decide
    rw [h];rfl)

lemma match_herm (d : K → Bool) : star (matching d) = matching d := by
  ext x y
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,matching]
  have h : moveWord d y = x ↔ moveWord d x = y := (move_inv d).eq_iff.trans eq_comm
  by_cases e : moveWord d x = y <;> simp [h,e]

def oldProb (t : ℝ) (x y : K → Fin 4) :=
  Complex.normSq (evolution (strongAdj base) t x y)

theorem sum_pair (d : K → Bool) (j : K) (x y : K → Fin 4) (t : ℝ) :
    quantum d t x y + quantum d t x (moveWord d y) = oldProb t x y + oldProb t x (moveWord d y) := by
  let C : Finset (K → Fin 4) := {y,moveWord d y}
  have h (u v : K → Fin 4) : (u ∈ C ↔ v ∈ C) ∨ matching d u v = 0 := by
    by_cases he : moveWord d u = v
    · subst v
      left
      simp [C, (move_inv d).eq_iff,move_inv d y,or_comm]
    · right; simp [matching,he]
  have e := FractalCoarse.actual_block_coarse (strongAdj base) (matching d) C
    (match_herm d) (comm_matching d) h t x
  simpa only [C,Finset.sum_pair (move_ne d j y),FractalCoarse.evolution] using! e

def cm (f : ℝ → ℝ) (T : ℝ) := T⁻¹ * ∫ t in (0:ℝ)..T, f t
lemma cm_re (f : ℝ → ℝ) (T : ℝ) : (avg (fun t => (f t : ℂ)) T).re = cm f T := by
  rw [avg,intervalIntegral.integral_ofReal,←Complex.ofReal_inv,←Complex.ofReal_mul]
  rfl

def P (x y : K → Fin 4) := row base base_herm x y
def Q (d : K → Bool) (x y : K → Fin 4) : ℝ :=
  (∑ u, ∑ v, if newEnergy d u = newEnergy d v then coeff (ampCoeff basis4 x y) u v else 0).re

theorem P_limit (x y : K → Fin 4) :
    Tendsto (cm (fun t => oldProb t x y)) atTop (𝓝 (P x y)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (row_tendsto base base_herm x y)
  simpa only [Function.comp_def,cm_re,Complex.ofReal_re] using! h

theorem Q_limit (d : K → Bool) (x y : K → Fin 4) :
    Tendsto (cm (fun t => quantum d t x y)) atTop (𝓝 (Q d x y)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (cesaro_limit (newEnergy d) (ampCoeff basis4 x y))
  unfold quantum
  simp_rw [coupled_amplitude]
  simpa only [Function.comp_def,cm_re] using! h

lemma Q_nonneg (d : K → Bool) (x y : K → Fin 4) : 0 ≤ Q d x y := by
  apply ge_of_tendsto (Q_limit d x y)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact mul_nonneg (inv_nonneg.mpr hT.le) (intervalIntegral.integral_nonneg hT.le
    (fun _ _ => Complex.normSq_nonneg _))

lemma cm_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (fun T => cm f T + cm g T) = cm (fun t => f t + g t) := by
  funext T
  rw [cm,cm,cm,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),mul_add]

theorem pair_mass (d : K → Bool) (j : K) (x y : K → Fin 4) :
    Q d x y + Q d x (moveWord d y) = P x y + P x (moveWord d y) := by
  have hp (z : K → Fin 4) : Continuous (fun t => oldProb t x z) := by
    unfold oldProb
    simp_rw [physical_amp base basis4 c4Lam square_basis]
    unfold amplitude phase
    fun_prop
  have hq (z : K → Fin 4) : Continuous (fun t => quantum d t x z) := by
    unfold quantum
    simp_rw [coupled_amplitude]
    unfold amplitude phase
    fun_prop
  have h := (Q_limit d x y).add (Q_limit d x (moveWord d y))
  have g := (P_limit x y).add (P_limit x (moveWord d y))
  rw [cm_add _ _ (hq _) (hq _)] at h
  rw [cm_add _ _ (hp _) (hp _)] at g
  simp_rw [sum_pair d j] at h
  exact tendsto_nhds_unique h g

#print axioms comm_matching
#print axioms sum_pair
#print axioms P_limit
#print axioms Q_limit
#print axioms pair_mass
end FractalSwitch
