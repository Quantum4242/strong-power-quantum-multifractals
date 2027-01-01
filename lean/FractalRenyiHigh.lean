import FractalReturnRate

/-! Orders α>1, including min-entropy: a subexponential physical return
probability implies vanishing entropy per coordinate, uniformly in all
initial words. No integrality, connectivity, or algebraicity is needed. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalRenyiHigh
open FractalRowLimit FractalReturnRate
variable {V:Type*} [Fintype V] [DecidableEq V]

theorem physical_return_pos (B:Matrix V V ℂ) (hB:B.IsHermitian) (n:ℕ) (x:Fin n→V) :
    0<row B hB x x := by
  obtain ⟨C,hC,h⟩:=uniform_return_lower B hB (1/2) (by norm_num) (by norm_num)
  exact (mul_pos hC (pow_pos (by norm_num : (0:ℝ)<1/2) _)).trans_le (h n x)

def returnRate (B:Matrix V V ℂ) (hB:B.IsHermitian) (n:ℕ) (x:Fin n→V) : ℝ :=
    -Real.log (row B hB x x)/(n:ℝ)

theorem returnRate_nonneg (B:Matrix V V ℂ) (hB:B.IsHermitian) (n:ℕ) (x:Fin n→V) :
    0≤returnRate B hB n x := by
  unfold returnRate
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (physical_return_pos B hB n x).le
    (return_le_one B hB x x))) (Nat.cast_nonneg _)

/-- Uniform entropy-rate cutoffs obtained from arbitrary nearby exponential
lower bounds. The logarithmic return rate tends to zero. -/
theorem returnRate_uniform_zero (B:Matrix V V ℂ) (hB:B.IsHermitian) :
    ∀ ε:ℝ,0<ε→∃ N:ℕ,∀ n:ℕ,N≤n→∀ x:Fin n→V,returnRate B hB n x<ε := by
  intro ε hε
  let r:=Real.exp (-ε/2)
  have hr:0<r:=Real.exp_pos _
  have hr1:r<1:=Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨C,hC,h⟩:=uniform_return_lower B hB r hr hr1
  obtain ⟨N,hN⟩:=exists_nat_gt (2*|Real.log C|/ε+1)
  refine ⟨N,fun n hn x=>?_⟩
  have hnn:(N:ℝ)≤n:=by exact_mod_cast hn
  have hNpos:0<(N:ℝ) := by
    have hh:0≤2*|Real.log C|/ε:=by positivity
    linarith
  have hnpos:0<(n:ℝ):=hNpos.trans_le hnn
  have hlog:=Real.log_le_log (mul_pos hC (pow_pos hr n)) (h n x)
  rw [Real.log_mul hC.ne' (pow_ne_zero _ hr.ne'),Real.log_pow,show Real.log r= -ε/2 from Real.log_exp _] at hlog
  have hb : 2*|Real.log C|<ε*(n:ℝ) := by
    have hh : 2*|Real.log C|/ε<(n:ℝ):=by linarith
    nlinarith [(div_lt_iff₀ hε).mp hh]
  unfold returnRate
  apply (div_lt_iff₀ hnpos).mpr
  nlinarith [neg_le_abs (Real.log C)]

def renyiRate (B:Matrix V V ℂ) (hB:B.IsHermitian) (α:ℝ) (n:ℕ) (x:Fin n→V) : ℝ :=
    -Real.log (∑ y:Fin n→V,row B hB x y^α)/((α-1)*(n:ℝ))

theorem renyi_power_bounds (B:Matrix V V ℂ) (hB:B.IsHermitian) (α:ℝ) (hα:1<α) (n:ℕ) (x:Fin n→V) :
    0<(∑ y:Fin n→V,row B hB x y^α) ∧
    row B hB x x^α ≤ (∑ y:Fin n→V,row B hB x y^α) ∧
    (∑ y:Fin n→V,row B hB x y^α)≤1 := by
  have hterm:=Finset.single_le_sum (f:=fun y:Fin n→V=>row B hB x y^α)
      (fun y _=>Real.rpow_nonneg (row_nonneg _ _ _ _) _) (mem_univ x)
  refine ⟨(Real.rpow_pos_of_pos (physical_return_pos B hB n x) _).trans_le hterm,hterm,?_⟩
  calc
    _≤∑ y:Fin n→V,row B hB x y:=Finset.sum_le_sum fun y _=>
      Real.rpow_le_self_of_le_one (row_nonneg _ _ _ _) (return_le_one _ _ _ _) hα.le
    _=1:=by
      have hi : @Pi.instFintype (Fin n) (fun _=>V) (fun a b=>propDecidable (a=b))
        inferInstance (fun _=>inferInstance) =
        @Pi.instFintype (Fin n) (fun _=>V) (instDecidableEqFin n)
        inferInstance (fun _=>inferInstance) := Subsingleton.elim _ _
      rw [←hi]
      exact row_sum B hB x

theorem renyiRate_compare (B:Matrix V V ℂ) (hB:B.IsHermitian) (α:ℝ) (hα:1<α)
    (n:ℕ) (hn:0<n) (x:Fin n→V) :
    0≤renyiRate B hB α n x ∧
      renyiRate B hB α n x≤α/(α-1)*returnRate B hB n x := by
  obtain ⟨hpos,hlo,hhi⟩:=renyi_power_bounds B hB α hα n x
  have hlog:=Real.log_le_log (Real.rpow_pos_of_pos (physical_return_pos B hB n x) α) hlo
  rw [Real.log_rpow (physical_return_pos B hB n x)] at hlog
  have hd:0<(α-1)*(n:ℝ):=by positivity
  unfold renyiRate returnRate
  refine ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hhi)) hd.le,?_⟩
  have hq := div_le_div_of_nonneg_right (show -Real.log (∑ y:Fin n→V,row B hB x y^α)
    ≤ -(α*Real.log (row B hB x x)) by linarith) hd.le
  apply hq.trans
  apply le_of_eq
  field_simp
  <;> ring

/-- The full α>1 branch of the generalized Rényi dimension (per log
base-size) vanishes for every sequence of initial words. -/
theorem renyiRate_uniform_zero (B:Matrix V V ℂ) (hB:B.IsHermitian) (α:ℝ) (hα:1<α) :
    ∀ ε:ℝ,0<ε→∃ N:ℕ,∀ n:ℕ,N≤n→∀ x:Fin n→V,
      0≤renyiRate B hB α n x ∧ renyiRate B hB α n x<ε := by
  intro ε hε
  have hfac:0<α/(α-1):=by positivity
  obtain ⟨N,hN⟩:=returnRate_uniform_zero B hB (ε/(α/(α-1))) (div_pos hε hfac)
  refine ⟨N+1,fun n hn x=>?_⟩
  have hpos:0<n:=by omega
  obtain ⟨hlo,hhi⟩:=renyiRate_compare B hB α hα n hpos x
  have ht:=hN n (by omega) x
  exact ⟨hlo,hhi.trans_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ hfac).mp ht)⟩

def renyiDimension (B:Matrix V V ℂ) (hB:B.IsHermitian) (α:ℝ) (n:ℕ) (x:Fin n→V) : ℝ :=
  renyiRate B hB α n x / Real.log (Fintype.card V:ℝ)

theorem high_renyi_dimension_uniform_zero [Nontrivial V]
    (B:Matrix V V ℂ) (hB:B.IsHermitian) (α:ℝ) (hα:1<α) :
    ∀ ε:ℝ,0<ε→∃ N:ℕ,∀ n:ℕ,N≤n→∀ x:Fin n→V,
      0≤renyiDimension B hB α n x ∧ renyiDimension B hB α n x<ε := by
  intro ε hε
  have hlog:0<Real.log (Fintype.card V:ℝ):=Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  obtain ⟨N,hN⟩:=renyiRate_uniform_zero B hB α hα (ε*Real.log (Fintype.card V:ℝ)) (mul_pos hε hlog)
  refine ⟨N,fun n hn x=>?_⟩
  obtain ⟨hlo,hhi⟩:=hN n hn x
  exact ⟨div_nonneg hlo hlog.le,(div_lt_iff₀ hlog).mpr hhi⟩

def maxProb (B:Matrix V V ℂ) (hB:B.IsHermitian) (n:ℕ) (x:Fin n→V) : ℝ :=
  (univ.image fun y:Fin n→V=>row B hB x y).max'
    ⟨row B hB x x, mem_image_of_mem _ (mem_univ x)⟩

theorem maxProb_bounds (B:Matrix V V ℂ) (hB:B.IsHermitian) (n:ℕ) (x:Fin n→V) :
    row B hB x x≤maxProb B hB n x ∧ maxProb B hB n x≤1 := by
  unfold maxProb
  constructor
  · exact Finset.le_max' _ _ (mem_image_of_mem _ (mem_univ x))
  · apply Finset.max'_le
    intro y hy
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hy
    exact return_le_one B hB x w

def minEntropyRate (B:Matrix V V ℂ) (hB:B.IsHermitian) (n:ℕ) (x:Fin n→V) : ℝ :=
  -Real.log (maxProb B hB n x)/(n:ℝ)

theorem minEntropyRate_compare (B:Matrix V V ℂ) (hB:B.IsHermitian) (n:ℕ) (x:Fin n→V) :
    0≤minEntropyRate B hB n x ∧ minEntropyRate B hB n x≤returnRate B hB n x := by
  obtain ⟨hlo,hhi⟩:=maxProb_bounds B hB n x
  have hp:0<maxProb B hB n x:=(physical_return_pos B hB n x).trans_le hlo
  unfold minEntropyRate returnRate
  exact ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le hhi)) (Nat.cast_nonneg n),
      div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (physical_return_pos B hB n x) hlo))
        (Nat.cast_nonneg n)⟩

theorem min_entropy_dimension_uniform_zero [Nontrivial V]
    (B:Matrix V V ℂ) (hB:B.IsHermitian) :
    ∀ ε:ℝ,0<ε→∃ N:ℕ,∀ n:ℕ,N≤n→∀ x:Fin n→V,
      0≤minEntropyRate B hB n x / Real.log (Fintype.card V:ℝ) ∧
      minEntropyRate B hB n x / Real.log (Fintype.card V:ℝ)<ε := by
  intro ε hε
  have hlog:0<Real.log (Fintype.card V:ℝ):=Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  obtain ⟨N,hN⟩:=returnRate_uniform_zero B hB (ε*Real.log (Fintype.card V:ℝ)) (mul_pos hε hlog)
  refine ⟨N,fun n hn x=>?_⟩
  obtain ⟨hlo,hhi⟩:=minEntropyRate_compare B hB n x
  exact ⟨div_nonneg hlo hlog.le,(div_lt_iff₀ hlog).mpr (hhi.trans_lt (hN n hn x))⟩


#print axioms physical_return_pos
#print axioms returnRate_nonneg
#print axioms returnRate_uniform_zero
#print axioms renyi_power_bounds
#print axioms renyiRate_compare
#print axioms renyiRate_uniform_zero
#print axioms high_renyi_dimension_uniform_zero
#print axioms maxProb_bounds
#print axioms minEntropyRate_compare
#print axioms min_entropy_dimension_uniform_zero
end FractalRenyiHigh
