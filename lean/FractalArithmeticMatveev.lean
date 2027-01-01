import FractalArithmeticPolynomial
import Matveev.StatementSigned
noncomputable section
open Finset Classical Filter ProbabilityTheory NumberField Height
open scoped BigOperators Topology Matrix
namespace FractalArithmetic
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open FractalTimeCLT FractalEmpirical FractalIIDMoments
variable {K:Type*} [Field K] [NumberField K] {d:ℕ}

def heightBound (σ:K→+*ℝ) (α:Fin d→K) (i:Fin d):ℝ :=
  max (logHeight₁ (α i)) (max |Real.log (σ (α i))| 1)

def gapConstant (σ:K→+*ℝ) (α:Fin d→K) : ℝ :=
  Matveev.CReal d*(Module.finrank ℚ K:ℝ)^2*
    (1+Real.log (Module.finrank ℚ K:ℝ))*∏ i,heightBound σ α i

theorem gapConstant_nonneg (σ:K→+*ℝ) (α:Fin d→K):0≤gapConstant σ α := by
  unfold gapConstant Matveev.CReal
  have hD:1≤(Module.finrank ℚ K:ℝ):=by exact_mod_cast Module.finrank_pos
  have hlog:=Real.log_nonneg hD
  have hA:∀ i,0≤heightBound σ α i:=fun i=>le_trans zero_le_one
    ((le_max_right _ _).trans (le_max_right _ _))
  have hp : 0≤∏ i,heightBound σ α i:=Finset.prod_nonneg fun i _=>hA i
  positivity

theorem algebraic_ratio_bound (hd:0<d) (σ:K→+*ℝ) (α:Fin d→K) (hα:∀ i,α i≠0)
    (n:ℕ) (w v:Fin n→Fin d) (hne:(∏ i,σ (α (w i)))≠∏ i,σ (α (v i))) :
    gamma (gapConstant σ α) n ≤ |(∏ i,σ (α (w i)))/(∏ i,σ (α (v i)))-1| := by
  let b:=exponentDiff w v
  have hnz: ∏ i,α (v i)≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>hα _)
  have hnzr: ∏ i,σ (α (v i))≠0:=by
    rw [←map_prod]
    exact fun h=>hnz (σ.injective (h.trans (map_zero σ).symm))
  have hΛ: ∏ i,α i ^ b i ≠ 1 := by
    rw [←field_product_ratio α hα w v]
    intro he
    have hh:∏ i,α (w i)=∏ i,α (v i):=(div_eq_one_iff_eq hnz).mp he
    apply hne
    simpa using congrArg σ hh
  have hA:∀ i,logHeight₁ (α i)≤heightBound σ α i ∧
      |Real.log (σ (α i))|≤heightBound σ α i ∧ 0.16≤heightBound σ α i:=by
    intro i
    refine ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),?_⟩
    exact (by norm_num : (0.16:ℝ)≤1).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB:∀ i,|(b i:ℝ)|≤(n:ℝ)+1:=fun i=>(exponentDiff_bound w v i).trans (by linarith)
  have hh:=Matveev.matveev_real_signed σ hd α hα b (heightBound σ α) hA ((n:ℝ)+1) hB hΛ
  try dsimp at hh
  change -(Matveev.CReal d*(Module.finrank ℚ K:ℝ)^2*
    (1+Real.log (Module.finrank ℚ K:ℝ))*(1+Real.log ((n:ℝ)+1))*
    ∏ i,heightBound σ α i) < Real.log |σ (∏ i,α i ^ b i)-1| at hh
  have hne' : σ (∏ i,α i ^ b i)-1≠0:=by
    intro h
    apply hΛ
    exact σ.injective ((sub_eq_zero.mp h).trans (map_one σ).symm)
  have he := Real.exp_lt_exp.mpr hh
  rw [Real.exp_log (abs_pos.mpr hne')] at he
  rw [←field_product_ratio α hα w v,map_div₀,map_prod,map_prod] at he
  unfold gamma gapConstant
  convert he.le using 2 <;> ring

theorem algebraic_relative_gap (hd:0<d) (σ:K→+*ℝ) (α:Fin d→K) (hα:∀ i,α i≠0)
    (n:ℕ) (w v:Fin n→Fin d) (c:ℝ) (hc:0<c)
    (hne:(∏ i,σ (α (w i)))≠∏ i,σ (α (v i))) :
    gamma (gapConstant σ α) n*
      max |c*(∏ i,σ (α (w i)))| |c*(∏ i,σ (α (v i)))| ≤
      |c*(∏ i,σ (α (w i)))-c*(∏ i,σ (α (v i)))| := by
  have hnz (w:Fin n→Fin d):∏ i,σ (α (w i))≠0:=Finset.prod_ne_zero_iff.mpr (fun i _ h=>hα _ (σ.injective (h.trans (map_zero σ).symm)))
  have h := ratio_to_gap _ _ _ (hnz w) (hnz v) (algebraic_ratio_bound hd σ α hα n w v hne)
    (algebraic_ratio_bound hd σ α hα n v w hne.symm)
  rw [←mul_sub,abs_mul,abs_mul,abs_mul,abs_of_pos hc,←mul_max_of_nonneg _ _ hc.le]
  nlinarith [mul_le_mul_of_nonneg_left h hc.le]


/-- Critical logarithmic observation return law for arbitrary nonzero real
algebraic spectral alphabet embedded in one number field. No gap hypothesis
is required: it is discharged by the pinned signed Matveev theorem. -/
theorem algebraic_critical_return (hd:0<d) (σ:K→+*ℝ) (α:Fin d→K) (hα:∀ i,α i≠0)
    (p:Fin d→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |σ (α j)|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>scalarReturn (prob p) (fun w:Fin n→Fin d=>c n*(∏ i,σ (α (w i))))
       (criticalClock p (σ∘α) c s n)) atTop
      (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) := by
  apply critical_scalarReturn p (σ∘α) hp hs hv (fun i _ h=>hα i (σ.injective (h.trans (map_zero σ).symm)))
    c (gamma (gapConstant σ α)) hc (gamma_pos _) s
  · intro n w v h
    exact algebraic_relative_gap hd σ α hα n w v (c n) (hc n) h
  · exact gamma_fast _ (gapConstant_nonneg σ α)

theorem algebraic_word_collision (σ:K→+*ℝ) (α:Fin d→K) (hα:∀ i,α i≠0)
    (b:Fin d→ℂ) (hb:∑ i,Complex.normSq (b i)=1)
    (hv:0<variance (fun i=>Complex.normSq (b i)) (fun j=>Real.log |σ (α j)|)) :
    Tendsto (fun n=>FractalFiniteInfo.collisionProb
      (FractalPhysical.energy (K:=Fin n) (σ∘α)) (wordAmp b)) atTop (𝓝 0) := by
  unfold FractalFiniteInfo.collisionProb FractalPhysical.energy
  simp_rw [wordAmp_normSq]
  exact product_collision_zero _ (σ∘α) (fun _=>Complex.normSq_nonneg _) hb hv
    (fun i _ h=>hα i (σ.injective (h.trans (map_zero σ).symm)))


#print axioms algebraic_critical_return
#print axioms algebraic_word_collision
#print axioms algebraic_relative_gap
end FractalArithmetic
