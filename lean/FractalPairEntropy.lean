import FractalEntropyFinite
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Probability mass on the orbits of an involution determines every entropy
up to the logarithm of the cell size.  Proofs do not assume that the
probability vectors have full support. -/
noncomputable section
open Finset Classical Filter
open scoped BigOperators Topology
namespace FractalPairEntropy

lemma rpow_add_lower (a b α : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 1 ≤ α) :
    a^α+b^α ≤ (a+b)^α := by
  by_cases h : a+b=0
  · have ha0 : a=0 := by linarith
    have hb0 : b=0 := by linarith
    simp [ha0,hb0,Real.zero_rpow (by linarith : α≠0)]
  have hc : 0<a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have ha' := Real.rpow_le_self_of_le_one (div_nonneg ha hc.le)
    (div_le_one_of_le₀ (by linarith) hc.le) hα
  have hb' := Real.rpow_le_self_of_le_one (div_nonneg hb hc.le)
    (div_le_one_of_le₀ (by linarith) hc.le) hα
  rw [Real.div_rpow ha hc.le] at ha'
  rw [Real.div_rpow hb hc.le] at hb'
  have hsum : a/(a+b)+b/(a+b)=1 := by rw [←add_div,div_self h]
  have hineq : (a^α+b^α)/(a+b)^α ≤ 1 := by rw [add_div]; linarith
  simpa using (div_le_iff₀ (Real.rpow_pos_of_pos hc _)).mp hineq

lemma midpoint_high (a b α : ℝ) (ha : 0≤a) (hb : 0≤b) (hα : 1≤α) :
    (a+b)^α ≤ 2^(α-1)*(a^α+b^α) := by
  have hc0 := (convexOn_rpow hα).2
  have h := @hc0 a ha b hb (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hhalf : (1/2:ℝ)*a+(1/2:ℝ)*b=(a+b)/2 := by ring
  rw [hhalf,Real.div_rpow (add_nonneg ha hb) (by norm_num : (0:ℝ)≤2)] at h
  have hc := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) α)).mp h
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2) α 1,Real.rpow_one]
  nlinarith

lemma midpoint_low (a b α : ℝ) (ha : 0≤a) (hb : 0≤b) (hα : 0≤α) (hα1 : α≤1) :
    a^α+b^α ≤ 2^(1-α)*(a+b)^α := by
  have hc0 := (Real.concaveOn_rpow hα hα1).2
  have h := @hc0 a ha b hb (1/2:ℝ) (1/2:ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have hhalf : (1/2:ℝ)*a+(1/2:ℝ)*b=(a+b)/2 := by ring
  rw [hhalf,Real.div_rpow (add_nonneg ha hb) (by norm_num : (0:ℝ)≤2)] at h
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2) 1 α,Real.rpow_one]
  have hh : a^α+b^α ≤ 2*((a+b)^α/2^α) := by linarith only [h]
  convert hh using 1 <;> ring

lemma entropy_pair_lower (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    Real.negMulLog (a+b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb
  · simp
  have h1:=Real.log_le_log ha (le_add_of_nonneg_right hb.le)
  have h2:=Real.log_le_log hb (le_add_of_nonneg_left ha.le)
  simp only [Real.negMulLog_def]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le,mul_le_mul_of_nonneg_left h2 hb.le]

lemma entropy_pair_upper (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    Real.negMulLog a+Real.negMulLog b ≤ Real.negMulLog (a+b)+(a+b)*Real.log 2 := by
  let p : Bool → ℝ := fun i => if i then a else b
  have hp : ∀ i, 0≤p i := by intro i; cases i <;> simp [p,ha,hb]
  have h:=FractalEntropyFinite.entropy_subprob_bound p hp
  simpa [FractalEntropyFinite.entropy,Fintype.sum_bool,p] using h

variable {W : Type*} [Fintype W]
def moment (p : W→ℝ) (α : ℝ) := ∑ x,p x^α
def pairlaw (e : W≃W) (p : W→ℝ) := fun x => p x+p (e x)

lemma sum_pair_transform (e : W≃W) (p : W→ℝ) (f : ℝ→ℝ) :
    (∑ x,(f (p x)+f (p (e x)))) = 2*(∑ x,f (p x)) := by
  rw [Finset.sum_add_distrib,e.sum_comp (fun x=>f (p x))]
  ring

theorem moment_compare_high (e : W≃W) (p q : W→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x)
    (hm : pairlaw e p = pairlaw e q) (α : ℝ) (hα : 1≤α) :
    moment q α ≤ 2^(α-1)*moment p α := by
  have h1 : 2*moment q α≤moment (pairlaw e q) α := by
    unfold moment
    rw [←sum_pair_transform e q (fun v=>v^α)]
    exact sum_le_sum fun x _=>rpow_add_lower _ _ _ (hq x) (hq (e x)) hα
  have h2 : moment (pairlaw e p) α≤2^(α-1)*(2*moment p α) := by
    unfold moment
    rw [←sum_pair_transform e p (fun v=>v^α),Finset.mul_sum]
    exact sum_le_sum fun x _=>midpoint_high _ _ _ (hp x) (hp (e x)) hα
  rw [hm] at h2
  linarith

theorem moment_compare_low (e : W≃W) (p q : W→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x)
    (hm : pairlaw e p = pairlaw e q) (α : ℝ) (hα : 0<α) (hα1 : α<1) :
    moment q α ≤ 2^(1-α)*moment p α := by
  have h1 : 2*moment q α≤2^(1-α)*moment (pairlaw e q) α := by
    unfold moment
    rw [←sum_pair_transform e q (fun v=>v^α),Finset.mul_sum]
    exact sum_le_sum fun x _=> midpoint_low _ _ _ (hq x) (hq (e x)) hα.le hα1.le
  have h2 : moment (pairlaw e p) α≤2*moment p α := by
    unfold moment
    rw [←sum_pair_transform e p (fun v=>v^α)]
    exact sum_le_sum fun x _=>FractalTypes.rpow_add_upper α _ _ hα hα1 (hp x) (hp (e x))
  rw [←hm] at h1
  have hh := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (1-α))
  have h := h1.trans hh
  nlinarith only [h]

theorem entropy_compare (e : W≃W) (p q : W→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x)
    (hm : pairlaw e p = pairlaw e q) (hp1 : ∑ x,p x=1) :
    FractalEntropyFinite.entropy q ≤ FractalEntropyFinite.entropy p+Real.log 2 := by
  have h1 : FractalEntropyFinite.entropy (pairlaw e p)≤2*FractalEntropyFinite.entropy p := by
    unfold FractalEntropyFinite.entropy
    rw [←sum_pair_transform e p Real.negMulLog]
    exact sum_le_sum fun x _=>entropy_pair_lower _ _ (hp x) (hp (e x))
  have hsum : ∑ x,pairlaw e q x=2 := by
    rw [←hm]
    unfold pairlaw
    rw [sum_add_distrib,e.sum_comp p,hp1]
    norm_num
  have h2 : 2*FractalEntropyFinite.entropy q≤FractalEntropyFinite.entropy (pairlaw e q)+2*Real.log 2 := by
    unfold FractalEntropyFinite.entropy
    rw [←sum_pair_transform e q Real.negMulLog]
    calc
      _≤∑ x:W,(Real.negMulLog (pairlaw e q x)+pairlaw e q x*Real.log 2):=
        sum_le_sum fun x _=>entropy_pair_upper _ _ (hq x) (hq (e x))
      _=_:=by rw [sum_add_distrib,←sum_mul,hsum]
  rw [←hm] at h2
  linarith

theorem shannon_error (e : W≃W) (p q : W→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x)
    (hm : pairlaw e p = pairlaw e q) (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1) :
    |FractalEntropyFinite.entropy p-FractalEntropyFinite.entropy q|≤Real.log 2 := by
  rw [abs_le]
  constructor
  · linarith [entropy_compare e p q hp hq hm hp1]
  · linarith [entropy_compare e q p hq hp hm.symm hq1]

theorem moment_pos (p : W→ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) (α : ℝ) :
    0<moment p α := by
  by_contra! h
  have hz : moment p α=0 := le_antisymm h (sum_nonneg fun x _=>Real.rpow_nonneg (hp x) _)
  have hz' := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun x:W=>p x^α)
    (fun x _=>Real.rpow_nonneg (hp x) _)).mp hz
  have h0 (x:W):p x=0 := by
    by_contra hn
    have hh:=Real.rpow_pos_of_pos (lt_of_le_of_ne (hp x) (Ne.symm hn)) α
    rw [hz' x (mem_univ x)] at hh
    exact lt_irrefl _ hh
  simp [h0] at hp1

lemma log_of_compare {a b s : ℝ} (ha : 0<a) (hb : 0<b) (h : a≤2^s*b) :
    Real.log a-Real.log b≤s*Real.log 2 := by
  have hh:=Real.log_le_log ha h
  rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) s).ne' hb.ne',
    Real.log_rpow (by norm_num : (0:ℝ)<2)] at hh
  linarith

theorem renyi_log_error (e : W≃W) (p q : W→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x)
    (hm : pairlaw e p = pairlaw e q) (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1) (α : ℝ) (hα : 0<α) :
    |Real.log (moment p α)-Real.log (moment q α)|≤|α-1| * Real.log 2 := by
  have hP:=moment_pos p hp hp1 α
  have hQ:=moment_pos q hq hq1 α
  rcases le_or_gt 1 α with h|h
  · have h1:=log_of_compare hQ hP (moment_compare_high e p q hp hq hm α h)
    have h2:=log_of_compare hP hQ (moment_compare_high e q p hq hp hm.symm α h)
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
    constructor <;> linarith
  · have h1:=log_of_compare hQ hP (moment_compare_low e p q hp hq hm α hα h)
    have h2:=log_of_compare hP hQ (moment_compare_low e q p hq hp hm.symm α hα h)
    rw [abs_of_neg (sub_neg.mpr h),abs_le]
    constructor <;> nlinarith

def renyi (p : W→ℝ) (α : ℝ) := Real.log (moment p α)/(1-α)

theorem renyi_error (e : W≃W) (p q : W→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x)
    (hm : pairlaw e p = pairlaw e q) (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1)
    (α : ℝ) (hα : 0<α) (hn : α≠1) :
    |renyi p α-renyi q α|≤Real.log 2 := by
  have h:=renyi_log_error e p q hp hq hm hp1 hq1 α hα
  unfold renyi
  rw [←sub_div,abs_div]
  apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn.symm))).2
  rw [abs_sub_comm 1 α]
  simpa only [mul_comm] using h

variable [Nonempty W]
def maximum (p : W→ℝ) := univ.sup' univ_nonempty p
lemma le_maximum (p : W→ℝ) (x : W) : p x≤maximum p := Finset.le_sup' p (mem_univ x)
lemma maximum_pos (p : W→ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1) : 0<maximum p := by
  by_contra! h
  have hz(x:W):p x=0 := le_antisymm ((le_maximum p x).trans h) (hp x)
  simp [hz] at hp1

theorem maximum_compare (e : W≃W) (p q : W→ℝ) (hq : ∀ x,0≤q x)
    (hm : pairlaw e p = pairlaw e q) : maximum q≤2*maximum p := by
  apply Finset.sup'_le
  intro x hx
  have h := congrFun hm x
  change p x+p (e x)=q x+q (e x) at h
  linarith [le_maximum p x,le_maximum p (e x),hq (e x)]

def minEntropy (p : W→ℝ) := -Real.log (maximum p)

theorem min_entropy_error (e : W≃W) (p q : W→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x)
    (hm : pairlaw e p = pairlaw e q) (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1) :
    |minEntropy p-minEntropy q|≤Real.log 2 := by
  have hP:=maximum_pos p hp hp1
  have hQ:=maximum_pos q hq hq1
  have h1:=maximum_compare e p q hq hm
  have h2:=maximum_compare e q p hp hm.symm
  have hh1:=Real.log_le_log hQ h1
  have hh2:=Real.log_le_log hP h2
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hP.ne'] at hh1
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hQ.ne'] at hh2
  unfold minEntropy
  rw [abs_le]
  constructor <;> linarith

#print axioms renyi_error
#print axioms min_entropy_error
#print axioms moment_compare_high
#print axioms moment_compare_low
#print axioms shannon_error
end FractalPairEntropy
