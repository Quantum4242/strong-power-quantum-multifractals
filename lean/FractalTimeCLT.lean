import FractalEmpirical
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open Finset Classical MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace FractalTimeCLT
open FractalEmpirical
variable {V:Type*} [Fintype V] [DecidableEq V]

def atomLaw (p f:V→ℝ):Measure ℝ:=
  Measure.sum fun i=>ENNReal.ofReal (p i) • Measure.dirac (f i)

theorem atomLaw_apply (p f:V→ℝ) (hp:∀ i,0≤p i) (s:Set ℝ) (hs:MeasurableSet s):
    atomLaw p f s=ENNReal.ofReal (∑ i,if f i∈s then p i else 0) := by
  unfold atomLaw
  rw [Measure.sum_apply _ hs,tsum_fintype,ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro i hi
    rw [Measure.smul_apply,Measure.dirac_apply' _ hs]
    by_cases h:f i∈s <;> simp [h,Set.indicator]
  · intro i hi
    split_ifs <;> simp [hp]

def atomProb (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1):ProbabilityMeasure ℝ :=
  ⟨atomLaw p f,⟨by rw [atomLaw_apply p f hp _ MeasurableSet.univ]; simp [hs]⟩⟩

theorem atomLaw_integral (p f:V→ℝ) (hp:∀ i,0≤p i) (g:ℝ→ℝ):
    (∫ x,g x ∂atomLaw p f)=∑ i,p i*g (f i) := by
  unfold atomLaw
  rw [integral_sum_dirac (fun i=>ENNReal.ofReal_ne_top),tsum_fintype]
  simp [ENNReal.toReal_ofReal,hp]

theorem atomLaw_charFun (p f:V→ℝ) (hp:∀ i,0≤p i) (t:ℝ):
    charFun (atomLaw p f) t=∑ i,(p i:ℂ)*Complex.exp ((t:ℂ)*(f i:ℂ)*Complex.I) := by
  rw [charFun_apply_real]
  unfold atomLaw
  rw [integral_sum_dirac (fun i=>ENNReal.ofReal_ne_top),tsum_fintype]
  simp [ENNReal.toReal_ofReal,hp,Complex.real_smul]

def standardizedSum (f:V→ℝ) (n:ℕ) (w:Fin n→V):ℝ:=
  (Real.sqrt n)⁻¹*(∑ i,f (w i))

def wordProb (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (n:ℕ):ProbabilityMeasure ℝ :=
  atomProb (prob p) (standardizedSum f n) (fun _=>prob_nonneg p hp _)
    (by unfold prob; rw [←Fintype.prod_sum (fun (_:Fin n) i=>p i)]; simp [hs])

theorem wordProb_charFun (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (n:ℕ) (t:ℝ):
    charFun (wordProb p f hp hs n) t =
      (charFun (atomLaw p f) ((Real.sqrt n)⁻¹*t))^n := by
  change charFun (atomLaw (prob p) (standardizedSum f n)) t=_
  rw [atomLaw_charFun _ _ (fun _=>prob_nonneg p hp _),atomLaw_charFun p f hp]
  rw [←show (∏ _:Fin n,∑ i,(p i:ℂ)*Complex.exp (((Real.sqrt n)⁻¹*t:ℝ)*(f i:ℂ)*Complex.I))=
      (∑ i,(p i:ℂ)*Complex.exp (((Real.sqrt n)⁻¹*t:ℝ)*(f i:ℂ)*Complex.I))^n by simp,
      Fintype.prod_sum]
  apply sum_congr rfl
  intro w hw
  rw [Finset.prod_mul_distrib,←Complex.ofReal_prod,prob,←Complex.exp_sum]
  congr 2
  unfold standardizedSum
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  ring

/-- Finite iid-word CLT directly via characteristic functions and Lévy,
using Mathlib's central limit expansion. No infinite product construction
or externally assumed limiting theorem is needed. -/
theorem wordProb_CLT (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (h0:∑ i,p i*f i=0) (h1:∑ i,p i*(f i)^2=1):
    Tendsto (wordProb p f hp hs) atTop (𝓝 (⟨gaussianReal 0 1,inferInstance⟩:ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp_rw [wordProb_charFun]
  change Tendsto (fun n:ℕ=>(charFun (atomLaw p f) ((Real.sqrt n)⁻¹*t))^n) atTop
      (𝓝 (charFun (gaussianReal 0 1) t))
  haveI : IsProbabilityMeasure (atomLaw p f):=(atomProb p f hp hs).prop
  have hmean:(∫ x:ℝ,x ∂atomLaw p f)=0:=by rw [atomLaw_integral p f hp]; exact h0
  have hsecond:(∫ x:ℝ,x^2 ∂atomLaw p f)=1:=by rw [atomLaw_integral p f hp]; exact h1
  have h:=tendsto_charFun_inv_sqrt_mul_pow (P:=atomLaw p f) (X:=id)
      measurable_id.aemeasurable hmean hsecond t
  rw [Measure.map_id] at h
  simpa [charFun_gaussianReal,neg_div] using h

theorem atomProb_apply_real (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (s:Set ℝ) (hm:MeasurableSet s):
    ((atomProb p f hp hs s:NNReal):ℝ)=∑ i,if f i∈s then p i else 0 := by
  change ((atomLaw p f s).toNNReal:ℝ)=_
  rw [atomLaw_apply p f hp s hm]
  exact ENNReal.toReal_ofReal (sum_nonneg fun i _=>by split_ifs <;> simp [hp])

def gaussProb (m:ℝ):ProbabilityMeasure ℝ:=⟨gaussianReal m 1,inferInstance⟩

theorem gaussian_CDF_null (m a:ℝ):
    gaussProb m (frontier (Set.Iic a))=0 := by
  rw [frontier_Iic]
  change (gaussianReal m 1 {a}).toNNReal=0
  rw [gaussianReal_absolutelyContinuous m one_ne_zero (measure_singleton a)]
  rfl

theorem wordProb_CDF (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (h0:∑ i,p i*f i=0) (h1:∑ i,p i*(f i)^2=1) (a:ℝ):
    Tendsto (fun n=>∑ w:Fin n→V,if standardizedSum f n w≤a then prob p w else 0)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic a)).toReal)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
      (wordProb_CLT p f hp hs h0 h1) (gaussian_CDF_null 0 a)
  have h' := NNReal.tendsto_coe.mpr h
  change Tendsto (fun n=>((wordProb p f hp hs n (Set.Iic a):NNReal):ℝ)) atTop
      (𝓝 (gaussianReal 0 1 (Set.Iic a)).toReal) at h'
  convert h' using 2 with n
  exact (atomProb_apply_real (prob p) (standardizedSum f n) (fun _=>prob_nonneg p hp _)
      (by unfold prob; rw [←Fintype.prod_sum (fun (_:Fin n) i=>p i)]; simp [hs]) (Set.Iic a) measurableSet_Iic).symm

theorem atomLaw_shift_charFun (p f:V→ℝ) (hp:∀ i,0≤p i) (c t:ℝ):
    charFun (atomLaw p (fun i=>f i-c)) t=
      charFun (atomLaw p f) t*Complex.exp (-(t:ℂ)*(c:ℂ)*Complex.I) := by
  rw [atomLaw_charFun p _ hp,atomLaw_charFun p f hp,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  push_cast
  rw [show (t:ℂ)*((f i:ℂ)-(c:ℂ))*Complex.I=
       (t:ℂ)*(f i:ℂ)*Complex.I+(-(t:ℂ)*(c:ℂ)*Complex.I) by ring,
      Complex.exp_add]
  ring

def shiftedProb (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (a:ℕ→ℝ) (n:ℕ):ProbabilityMeasure ℝ :=
  atomProb (prob p) (fun w=>standardizedSum f n w-a n) (fun _=>prob_nonneg p hp _)
    (by unfold prob; rw [←Fintype.prod_sum (fun (_:Fin n) i=>p i)]; simp [hs])

theorem shifted_wordProb_CLT (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (h0:∑ i,p i*f i=0) (h1:∑ i,p i*(f i)^2=1)
    (a:ℕ→ℝ) (c:ℝ) (ha:Tendsto a atTop (𝓝 c)):
    Tendsto (shiftedProb p f hp hs a) atTop (𝓝 (gaussProb (-c))) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hchar := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (wordProb_CLT p f hp hs h0 h1) t
  have hfactor : Tendsto (fun n=>Complex.exp (-(t:ℂ)*(a n:ℂ)*Complex.I)) atTop
      (𝓝 (Complex.exp (-(t:ℂ)*(c:ℂ)*Complex.I))) :=
    ((ha.ofReal.const_mul (-(t:ℂ))).mul_const Complex.I).cexp
  have h:=hchar.mul hfactor
  have he (n:ℕ):charFun (shiftedProb p f hp hs a n) t=
      charFun (wordProb p f hp hs n) t*Complex.exp (-(t:ℂ)*(a n:ℂ)*Complex.I):=
    atomLaw_shift_charFun (prob p) (standardizedSum f n) (fun _=>prob_nonneg p hp _) (a n) t
  simp_rw [he]
  have hh : charFun (gaussianReal 0 1) t*Complex.exp (-(t:ℂ)*(c:ℂ)*Complex.I)=
      charFun (gaussProb (-c)) t := by
    change _=charFun (gaussianReal (-c) 1) t
    rw [charFun_gaussianReal,charFun_gaussianReal,←Complex.exp_add]
    push_cast
    congr 1
    ring
  exact hh ▸ h

theorem wordProb_CDF_moving (p f:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (h0:∑ i,p i*f i=0) (h1:∑ i,p i*(f i)^2=1)
    (a:ℕ→ℝ) (c:ℝ) (ha:Tendsto a atTop (𝓝 c)):
    Tendsto (fun n=>∑ w:Fin n→V,if standardizedSum f n w≤a n then prob p w else 0)
      atTop (𝓝 ((gaussianReal 0 1 (Set.Iic c)).toReal)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
      (shifted_wordProb_CLT p f hp hs h0 h1 a c ha) (gaussian_CDF_null (-c) 0)
  have h' := NNReal.tendsto_coe.mpr h
  have hshift : gaussianReal (-c) 1 (Set.Iic 0)=gaussianReal 0 1 (Set.Iic c) := by
    rw [←zero_sub c,←gaussianReal_map_sub_const,Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage,Set.mem_Iic]
    constructor <;> intro hh <;> linarith
  change Tendsto (fun n=>((shiftedProb p f hp hs a n (Set.Iic 0):NNReal):ℝ)) atTop
      (𝓝 (gaussianReal (-c) 1 (Set.Iic 0)).toReal) at h'
  rw [hshift] at h'
  convert h' using 2 with n
  have he := atomProb_apply_real (prob p) (fun w=>standardizedSum f n w-a n) (fun _=>prob_nonneg p hp _)
      (by unfold prob; rw [←Fintype.prod_sum (fun (_:Fin n) i=>p i)]; simp [hs]) (Set.Iic 0) measurableSet_Iic
  symm
  exact he.trans (sum_congr rfl fun w _=>by simp [Set.mem_Iic,sub_nonpos])

#print axioms atomLaw_shift_charFun
#print axioms shifted_wordProb_CLT
#print axioms wordProb_CDF_moving
#print axioms atomProb_apply_real
#print axioms gaussian_CDF_null
#print axioms wordProb_CDF
#print axioms atomLaw_apply
#print axioms atomLaw_integral
#print axioms atomLaw_charFun
#print axioms wordProb_charFun
#print axioms wordProb_CLT
end FractalTimeCLT
