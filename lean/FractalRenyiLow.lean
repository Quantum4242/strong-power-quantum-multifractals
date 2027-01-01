import FractalTypes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Low-order multifractal pressure, with the coherent zero sector
retained. Histogram counting supplies the polynomial upper prefactor;
a positive Haar neighbourhood supplies the matching exponential rate. -/
noncomputable section
open Finset Classical Filter MeasureTheory Set
open scoped BigOperators Topology Matrix ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
namespace FractalRenyiLow
open FractalHaar FractalHaarPhysical FractalBridge FractalSpectral FractalPhysicalLimit
open FractalRowLimit FractalMarginal FractalReturnRate FractalTypes FractalEmpirical
variable {V:Type*} [Fintype V] [DecidableEq V]

def pressureAt (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (α:ℝ)
    (g:space hB.eigenvalues) : ℝ := pressure (positionLaw B hB x) α g

def lowMoment (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (α:ℝ) (n:ℕ) : ℝ :=
    ∑ y:Fin n→V,(row B hB (fun _=>x) y)^α

theorem moment_ge_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (α:ℝ) (hα:0<α) (hα1:α<1) (n:ℕ) : 1≤lowMoment B hB x α n := by
  unfold lowMoment
  have hs:=row_sum B hB (fun _:Fin n=>x)
  have hi : @Pi.instFintype (Fin n) (fun _=>V) (fun a b=>propDecidable (a=b))
    inferInstance (fun _=>inferInstance) =
    @Pi.instFintype (Fin n) (fun _=>V) (instDecidableEqFin n)
    inferInstance (fun _=>inferInstance) := Subsingleton.elim _ _
  rw [hi] at hs
  rw [←hs]
  apply Finset.sum_le_sum
  intro y hy
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' (row_nonneg B hB _ y)
       (return_le_one B hB _ y) hα.le hα1.le

theorem row_split_upper (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (n:ℕ) (y:Fin n→V) :
    row B hB (fun _=>x) y≤
      (if y=(fun _:Fin n=>x) then 1 else 0)+
      prob (positionLaw B hB x 1) y+FractalMixture.mixture (μ hB.eigenvalues) (positionLaw B hB x) y := by
  by_cases hy:y=fun _=>x
  · rw [if_pos hy]
    exact (return_le_one B hB _ _).trans
      (by linarith [prob_nonneg (positionLaw B hB x 1) (positionLaw_nonneg B hB x 1) y,
        mixture_nonneg_general (μ hB.eigenvalues) (positionLaw B hB x)
           (fun g v=>positionLaw_nonneg B hB x g v) y])
  · rw [if_neg hy,zero_add,row_nonzero_form,if_neg (Ne.symm hy),zero_sub,Complex.normSq_neg]
    have hp:Complex.normSq (∏ i:Fin n,qEntry hB.eigenvalues (specBasis B hB) x (y i))=
        prob (positionLaw B hB x 1) y := by
      rw [map_prod]
      unfold prob positionLaw localReadout qEntry
      apply Finset.prod_congr rfl
      intro i hi
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have h1 : (↑((1:space hB.eigenvalues).2.1 j):ℂ)=1 := rfl
      rw [h1,mul_one]
    rw [hp]
    rfl

theorem lowMoment_upper (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (α:ℝ) (hα:0<α) (hα1:α<1) (g₀:space hB.eigenvalues)
    (hmax:∀ g,pressureAt B hB x α g≤pressureAt B hB x α g₀) (n:ℕ) :
    lowMoment B hB x α n≤(2+((n+1:ℕ):ℝ)^Fintype.card V)*
      (max 1 (pressureAt B hB x α g₀))^n := by
  let p:=positionLaw B hB x
  let M:=pressureAt B hB x α g₀
  let R:=max 1 M
  let d:(Fin n→V)→ℝ:=fun y=>if y=(fun _:Fin n=>x) then 1 else 0
  have hd (y:Fin n→V) : 0≤d y:=by unfold d; split_ifs <;> norm_num
  have hp (y:Fin n→V) : 0≤prob (p 1) y:=prob_nonneg (p 1) (positionLaw_nonneg B hB x 1) y
  have hm (y:Fin n→V) : 0≤FractalMixture.mixture (μ hB.eigenvalues) p y :=
      mixture_nonneg_general _ p (fun g v=>positionLaw_nonneg B hB x g v) y
  have hsumD : ∑ y:Fin n→V,(d y)^α=1 := by
    unfold d
    simp_rw [apply_ite (fun b:ℝ=>b^α),Real.one_rpow,Real.zero_rpow hα.ne']
    simp
  have hsum (y:Fin n→V) : (row B hB (fun _=>x) y)^α≤(d y)^α+(prob (p 1) y)^α+
        (FractalMixture.mixture (μ hB.eigenvalues) p y)^α := by
    apply (Real.rpow_le_rpow (row_nonneg B hB _ _) (row_split_upper B hB x n y) hα.le).trans
    exact (rpow_add_upper α _ _ hα hα1 (add_nonneg (hd y) (hp y)) (hm y)).trans
      (add_le_add (rpow_add_upper α _ _ hα hα1 (hd y) (hp y)) le_rfl)
  have hP : ∑ y:Fin n→V,(prob (p 1) y)^α=(pressureAt B hB x α 1)^n :=
    power_sum_product (p 1) (positionLaw_nonneg B hB x 1) α n
  have hMix:=mixture_power_upper (μ hB.eigenvalues) p (fun g v=>positionLaw_nonneg B hB x g v)
     (positionLaw_continuous B hB x) α hα g₀ hmax n
  have hM:0≤M:=sum_nonneg fun _ _=>Real.rpow_nonneg (positionLaw_nonneg B hB x g₀ _) _
  have hR:1≤R:=le_max_left _ _
  have hP' : (pressureAt B hB x α 1)^n≤R^n :=
    pow_le_pow_left₀ (sum_nonneg fun _ _=>Real.rpow_nonneg (positionLaw_nonneg B hB x 1 _) _)
      ((hmax 1).trans (le_max_right _ _)) n
  have hM' : M^n≤R^n:=pow_le_pow_left₀ hM (le_max_right _ _) n
  unfold lowMoment
  calc
    _≤∑ y:Fin n→V,((d y)^α+(prob (p 1) y)^α+(FractalMixture.mixture (μ hB.eigenvalues) p y)^α) :=
      Finset.sum_le_sum fun y _=>hsum y
    _=1+(pressureAt B hB x α 1)^n+∑ y:Fin n→V,(FractalMixture.mixture (μ hB.eigenvalues) p y)^α:=by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hsumD,hP]
    _≤R^n+R^n+((n+1:ℕ):ℝ)^Fintype.card V*R^n :=
      add_le_add (add_le_add (one_le_pow₀ hR) hP')
       (hMix.trans (mul_le_mul_of_nonneg_left hM' (by positivity)))
    _=_:=by dsimp [R,M]; ring

def nearPrior (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (g₀:space hB.eigenvalues) (r:ℝ) : Set (space hB.eigenvalues) :=
  ⋂ y:V,if 0<positionLaw B hB x g₀ y then
    {g|r*positionLaw B hB x g₀ y<positionLaw B hB x g y} else univ

theorem nearPrior_open (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (g₀:space hB.eigenvalues) (r:ℝ) : IsOpen (nearPrior B hB x g₀ r) := by
  unfold nearPrior
  apply isOpen_iInter_of_finite
  intro y
  split_ifs
  · exact isOpen_lt continuous_const (positionLaw_continuous B hB x y)
  · exact isOpen_univ

theorem nearPrior_contains (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (g₀:space hB.eigenvalues) (r:ℝ) (hr:r<1) : g₀∈nearPrior B hB x g₀ r := by
  unfold nearPrior
  apply mem_iInter.mpr
  intro y
  split_ifs with h
  · change r*positionLaw B hB x g₀ y<positionLaw B hB x g₀ y
    simpa using mul_lt_mul_of_pos_right hr h
  · exact mem_univ _

theorem nearPrior_bound (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (g₀ g:space hB.eigenvalues) (r:ℝ) (hy:g∈nearPrior B hB x g₀ r) (y:V) :
    r*positionLaw B hB x g₀ y≤positionLaw B hB x g y := by
  rcases lt_or_eq_of_le (positionLaw_nonneg B hB x g₀ y) with h|h
  · have h0:=mem_iInter.mp hy y
    rw [if_pos h] at h0
    exact h0.le
  · rw [←h,mul_zero]
    exact positionLaw_nonneg B hB x g y

theorem lowMoment_lower (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (α:ℝ) (hα:0<α) (g₀:space hB.eigenvalues) (r:ℝ) (hr:0<r) (hr1:r<1) :
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ,C*(r^α*pressureAt B hB x α g₀)^n≤lowMoment B hB x α n := by
  let p:=positionLaw B hB x
  let E:=nearPrior B hB x g₀ r
  let c:ℝ:=(μ hB.eigenvalues).real E
  have hE:MeasurableSet E:=(nearPrior_open B hB x g₀ r).measurableSet
  have hc:0<c:=ENNReal.toReal_pos ((nearPrior_open B hB x g₀ r).measure_pos (μ hB.eigenvalues)
      ⟨g₀,nearPrior_contains B hB x g₀ r hr1⟩).ne' (measure_ne_top _ _)
  refine ⟨c^α,Real.rpow_pos_of_pos hc _,fun n=>?_⟩
  have hrow (y:Fin n→V) : c*(r^n*prob (p g₀) y)≤row B hB (fun _=>x) y := by
    have hdom (g:space hB.eigenvalues) :
        E.indicator (fun _=>r^n*prob (p g₀) y) g≤nonzeroProb B hB (fun _=>x) y g := by
      by_cases hy:g∈E
      · rw [Set.indicator_of_mem hy]
        unfold nonzeroProb prob
        have ht:=Finset.prod_le_prod₀ (s:=univ) (f:=fun i:Fin n=>r*p g₀ (y i))
           (g:=fun i:Fin n=>p g (y i)) (fun i _=>mul_nonneg hr.le (positionLaw_nonneg B hB x g₀ _))
           (fun i _=>nearPrior_bound B hB x g₀ g r hy (y i))
        simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using ht
      · rw [Set.indicator_of_notMem hy]
        exact nonzeroProb_nonneg B hB _ _ _
    have ht:=integral_mono ((integrable_const (r^n*prob (p g₀) y)).indicator hE)
      (nonzeroProb_integrable B hB (fun _=>x) y) hdom
    rw [integral_indicator_const _ hE,smul_eq_mul] at ht
    rw [row_nonzero_form]
    exact ht.trans (le_add_of_nonneg_left (Complex.normSq_nonneg _))
  have hterm (y:Fin n→V) : c^α*((r^α)^n*(prob (p g₀) y)^α)≤(row B hB (fun _=>x) y)^α := by
    have ht:=Real.rpow_le_rpow (mul_nonneg hc.le (mul_nonneg (pow_nonneg hr.le _) (prob_nonneg _ (positionLaw_nonneg B hB x g₀) _)))
      (hrow y) hα.le
    rw [Real.mul_rpow hc.le (mul_nonneg (pow_nonneg hr.le _) (prob_nonneg _ (positionLaw_nonneg B hB x g₀) _)),
      Real.mul_rpow (pow_nonneg hr.le _) (prob_nonneg _ (positionLaw_nonneg B hB x g₀) _),
      ←Real.rpow_natCast_mul hr.le, mul_comm (_:ℝ) α,Real.rpow_mul hr.le,Real.rpow_natCast] at ht
    exact ht
  unfold lowMoment
  calc
    _=∑ y:Fin n→V,c^α*((r^α)^n*(prob (p g₀) y)^α):=by
      simp_rw [←Finset.mul_sum]
      rw [power_sum_product (p g₀) (positionLaw_nonneg B hB x g₀) α n,mul_pow]
      rfl
    _≤_:=sum_le_sum fun y _=>hterm y

def lowLogRate (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V) (α:ℝ) (n:ℕ) : ℝ :=
  Real.log (lowMoment B hB x α n)/(n:ℝ)

theorem logRate_upper_eventual (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (α:ℝ) (hα:0<α) (hα1:α<1) (g₀:space hB.eigenvalues)
    (hmax:∀ g,pressureAt B hB x α g≤pressureAt B hB x α g₀) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ n:ℕ in atTop,lowLogRate B hB x α n<Real.log (max 1 (pressureAt B hB x α g₀))+ε := by
  let R:=max 1 (pressureAt B hB x α g₀)
  let m:=Fintype.card V
  let A:ℝ:=3*2^m
  have hR:1≤R:=le_max_left _ _
  have hA:0<A:=by dsimp [A]; positivity
  have hninv : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlogdiv:Tendsto (fun n:ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsmall:Tendsto (fun n:ℕ=>Real.log A/(n:ℝ)+(m:ℝ)*(Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (hninv.const_mul (Real.log A)).add (hlogdiv.const_mul (m:ℝ))
  filter_upwards [(Metric.tendsto_nhds.mp hsmall ε hε),eventually_gt_atTop (0:ℕ)] with n hsmalln hn
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hnp:0<(n:ℝ):=by positivity
  have hmon:((n+1:ℕ):ℝ)^m≤(2*(n:ℝ))^m:=by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hpow:1≤(2*(n:ℝ))^m:=one_le_pow₀ (by linarith)
  have hb : lowMoment B hB x α n≤A*(n:ℝ)^m*R^n := by
    have h:=lowMoment_upper B hB x α hα hα1 g₀ hmax n
    change lowMoment B hB x α n≤A*(n:ℝ)^m*R^n
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
    change 2+((n+1:ℕ):ℝ)^m≤A*(n:ℝ)^m
    unfold A
    rw [mul_assoc,←mul_pow]
    linarith
  have hpos:0<lowMoment B hB x α n:=(by norm_num: (0:ℝ)<1).trans_le (moment_ge_one B hB x α hα hα1 n)
  have hlog:=Real.log_le_log hpos hb
  rw [Real.log_mul (mul_ne_zero hA.ne' (pow_ne_zero _ hnp.ne')) (pow_ne_zero _ (by linarith)),
    Real.log_mul hA.ne' (pow_ne_zero _ hnp.ne'),Real.log_pow,Real.log_pow] at hlog
  have he:lowLogRate B hB x α n≤Real.log R+Real.log A/(n:ℝ)+(m:ℝ)*(Real.log (n:ℝ)/(n:ℝ)):=by
    unfold lowLogRate
    apply (div_le_iff₀ hnp).mpr
    calc
      _≤Real.log A+(m:ℝ)*Real.log (n:ℝ)+(n:ℝ)*Real.log R:=hlog
      _=_:=by field_simp; ring
  rw [Real.dist_eq,sub_zero,abs_lt] at hsmalln
  linarith [hsmalln.2]

theorem logRate_lower_eventual (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (α:ℝ) (hα:0<α) (hα1:α<1) (g₀:space hB.eigenvalues)
    (ε:ℝ) (hε:0<ε) :
    ∀ᶠ n:ℕ in atTop,Real.log (max 1 (pressureAt B hB x α g₀))-ε<lowLogRate B hB x α n := by
  let M:=pressureAt B hB x α g₀
  by_cases hM:M≤1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp:=Real.log_nonneg (moment_ge_one B hB x α hα hα1 n)
    have h:0≤lowLogRate B hB x α n:=div_nonneg hp (Nat.cast_nonneg n)
    change Real.log (max 1 M)-ε<_
    rw [max_eq_left hM,Real.log_one,zero_sub]
    linarith
  · have hM':1<M:=lt_of_not_ge hM
    let r:=Real.exp (-ε/(2*α))
    have hr:0<r:=Real.exp_pos _
    have hr1:r<1:=Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
    obtain ⟨C,hC,hlo⟩:=lowMoment_lower B hB x α hα g₀ r hr hr1
    have hR:0<r^α*M:=mul_pos (Real.rpow_pos_of_pos hr _) (by linarith)
    have hlogR:Real.log (r^α*M)=Real.log M-ε/2:=by
      rw [Real.log_mul (Real.rpow_pos_of_pos hr _).ne' (by linarith),Real.log_rpow hr,show Real.log r= -ε/(2*α) from Real.log_exp _]
      field_simp
      ring
    have ht:Tendsto (fun n:ℕ=>Real.log C/(n:ℝ)) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log C)
    filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by linarith),eventually_gt_atTop (0:ℕ)] with n hn' hn
    have hnpos:0<(n:ℝ):=by positivity
    have hl:=Real.log_le_log (mul_pos hC (pow_pos hR n)) (hlo n)
    change Real.log (C*(r^α*M)^n)≤Real.log (lowMoment B hB x α n) at hl
    rw [Real.log_mul hC.ne' (pow_ne_zero _ hR.ne'),Real.log_pow,hlogR] at hl
    have hb:Real.log C/(n:ℝ)+Real.log M-ε/2≤lowLogRate B hB x α n:=by
      unfold lowLogRate
      apply (le_div_iff₀ hnpos).mpr
      calc
        _=Real.log C+(n:ℝ)*(Real.log M-ε/2):=by field_simp; ring
        _≤_:=hl
    rw [Real.dist_eq,sub_zero,abs_lt] at hn'
    change Real.log (max 1 M)-ε<_
    rw [max_eq_right hM'.le]
    linarith [hn'.1]

/-- Exact low-order pressure rate, including the coherent zero sector.
The cap at one is essential when the visible spectral mass is below one. -/
theorem lowLogRate_tendsto (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (α:ℝ) (hα:0<α) (hα1:α<1) (g₀:space hB.eigenvalues)
    (hmax:∀ g,pressureAt B hB x α g≤pressureAt B hB x α g₀) :
    Tendsto (lowLogRate B hB x α) atTop (𝓝 (Real.log (max 1 (pressureAt B hB x α g₀)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [logRate_upper_eventual B hB x α hα hα1 g₀ hmax ε hε,
    logRate_lower_eventual B hB x α hα hα1 g₀ ε hε] with n hu hl
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem low_dimension_exact [Nontrivial V] (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (α:ℝ) (hα:0<α) (hα1:α<1) :
    ∃ g₀:space hB.eigenvalues,(∀ g,pressureAt B hB x α g≤pressureAt B hB x α g₀) ∧
      Tendsto (fun n:ℕ=>lowLogRate B hB x α n/((1-α)*Real.log (Fintype.card V:ℝ))) atTop
      (𝓝 (Real.log (max 1 (pressureAt B hB x α g₀))/((1-α)*Real.log (Fintype.card V:ℝ)))) := by
  obtain ⟨g₀,hg⟩:=exists_pressure_max (positionLaw B hB x) (positionLaw_continuous B hB x) α hα
  exact ⟨g₀,hg,(lowLogRate_tendsto B hB x α hα hα1 g₀ hg).div_const _⟩


#print axioms moment_ge_one
#print axioms row_split_upper
#print axioms lowMoment_upper
#print axioms nearPrior_open
#print axioms nearPrior_contains
#print axioms nearPrior_bound
#print axioms lowMoment_lower
#print axioms logRate_upper_eventual
#print axioms logRate_lower_eventual
#print axioms lowLogRate_tendsto
#print axioms low_dimension_exact
end FractalRenyiLow
