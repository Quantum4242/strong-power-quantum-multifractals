import FractalLatentRange
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fourier coefficient evaluation of the exact integral of x log x
for x=|1-rz|² on the unit circle, including the singular endpoint r=1. -/
noncomputable section
open Classical Finset MeasureTheory Filter Set
open scoped Topology ComplexConjugate BigOperators
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace FractalLatent

def circleA (r:ℝ) (z:Circle) : ℝ := Complex.normSq (1-(r:ℂ)*(z:ℂ))
lemma circleA_nonneg (r:ℝ) (z:Circle) : 0≤circleA r z := Complex.normSq_nonneg _
lemma circleA_cont (r:ℝ) : Continuous (circleA r) := by unfold circleA; fun_prop

lemma circleA_formula (r:ℝ) (z:Circle) : circleA r z=1+r^2-2*r*(z:ℂ).re := by
  have h:=Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  unfold circleA
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,zero_add,sub_zero,
    add_zero,zero_sub]
  nlinarith [congrArg (fun x:ℝ=>x*r^2) h]

lemma circleA_cast (r:ℝ) (z:Circle) :
    (circleA r z:ℂ)=(1+(r:ℂ)^2)-(r:ℂ)*(z:ℂ)-(r:ℂ)*conj (z:ℂ) := by
  rw [circleA_formula]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,pow_two] <;> ring

lemma circleA_le_four (r:ℝ) (hr:0≤r) (hr1:r≤1) (z:Circle) : circleA r z≤4 := by
  rw [circleA_formula]
  have hz: -1≤(z:ℂ).re:=(realPart_bound z).1
  have h0:=mul_le_mul_of_nonneg_left hz hr
  nlinarith [mul_le_mul_of_nonneg_left hr1 hr]

lemma pure_pow_average (k:ℕ) :
    (∫ z:Circle,(z:ℂ)^k ∂circleLaw)=if k=0 then 1 else 0 := by
  simpa using circle_pow_pair k 0

lemma ave_circleA_mul_pow (r:ℝ) (n:ℕ) :
    (∫ z:Circle,(circleA r z:ℂ)*(z:ℂ)^(n+1) ∂circleLaw) =
      if n=0 then -(r:ℂ) else 0 := by
  have h(z:Circle): (circleA r z:ℂ)*(z:ℂ)^(n+1)=
      (1+(r:ℂ)^2)*(z:ℂ)^(n+1)-(r:ℂ)*(z:ℂ)^(n+2)-
        (r:ℂ)*((z:ℂ)^(n+1)*conj ((z:ℂ)^1)) := by
    rw [circleA_cast]
    simp only [pow_succ, pow_one]
    ring
  simp_rw [h]
  have hi (k:ℕ): Integrable (fun z:Circle=>(z:ℂ)^k) circleLaw:=
    ((show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj:Integrable (fun z:Circle=>(z:ℂ)^(n+1)*conj ((z:ℂ)^1)) circleLaw := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).pow _).mul ((show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).pow 1).star
    · exact HasCompactSupport.of_compactSpace _
  have hi₁:Integrable (fun z:Circle=>(1+(r:ℂ)^2)*(z:ℂ)^(n+1)) circleLaw := (hi (n+1)).const_mul _
  have hi₂:Integrable (fun z:Circle=>(r:ℂ)*(z:ℂ)^(n+2)) circleLaw := (hi (n+2)).const_mul _
  have hi₃:Integrable (fun z:Circle=>(r:ℂ)*((z:ℂ)^(n+1)*conj ((z:ℂ)^1))) circleLaw := hj.const_mul _
  have he₁:=integral_sub (hi₁.sub hi₂) hi₃
  have he₂:=integral_sub hi₁ hi₂
  simp only [Pi.sub_apply] at he₁ he₂
  rw [he₁,he₂]
  simp_rw [integral_const_mul,pure_pow_average,circle_pow_pair]
  by_cases hn:n=0 <;> simp [hn]

lemma ave_circleA (r:ℝ) :
    (∫ z:Circle,circleA r z ∂circleLaw)=1+r^2 := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [circleA_cast]
  have hi:Integrable (fun z:Circle=>(z:ℂ)) circleLaw:=
    (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj:Integrable (fun z:Circle=>conj (z:ℂ)) circleLaw:=
    (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).star.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₁:Integrable (fun _:Circle=>(1+(r:ℂ)^2)) circleLaw:=integrable_const _
  have hi₂:Integrable (fun z:Circle=>(r:ℂ)*(z:ℂ)) circleLaw:=hi.const_mul _
  have hi₃:Integrable (fun z:Circle=>(r:ℂ)*conj (z:ℂ)) circleLaw:=hj.const_mul _
  have he₁:=integral_sub (hi₁.sub hi₂) hi₃
  have he₂:=integral_sub hi₁ hi₂
  simp only [Pi.sub_apply] at he₁ he₂
  rw [he₁,he₂,integral_const_mul,integral_const_mul,integral_conj]
  have h:(∫ z:Circle,(z:ℂ) ∂circleLaw)=0:=by simpa using pure_pow_average 1
  rw [h]
  simp

def logTerm (r:ℝ) (n:ℕ) (z:Circle) : ℂ :=
  (circleA r z:ℂ)*(((r:ℂ)*(z:ℂ))^(n+1)/(n+1:ℕ))

lemma logTerm_cont (r:ℝ) (n:ℕ) : Continuous (logTerm r n) := by
  unfold logTerm
  exact (Complex.continuous_ofReal.comp (circleA_cont r)).mul
    (((continuous_const.mul (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).pow _).div_const _)

lemma logTerm_average (r:ℝ) (n:ℕ) :
    (∫ z:Circle,logTerm r n z ∂circleLaw)=if n=0 then -(r:ℂ)^2 else 0 := by
  have h (z:Circle):logTerm r n z=(((r:ℂ)^(n+1)/(n+1:ℕ)))*((circleA r z:ℂ)*(z:ℂ)^(n+1)) := by unfold logTerm; rw [mul_pow]; ring
  simp_rw [h,integral_const_mul,ave_circleA_mul_pow]
  by_cases hn:n=0 <;> simp [hn] <;> ring

lemma logTerm_bound (r:ℝ) (hr:0≤r) (hr1:r≤1) (n:ℕ) (z:Circle) :
    ‖logTerm r n z‖≤4*r^(n+1) := by
  unfold logTerm
  rw [norm_mul,norm_div,norm_pow,norm_mul,Circle.norm_coe,mul_one]
  simp only [Complex.norm_real,Real.norm_of_nonneg hr,Real.norm_of_nonneg (circleA_nonneg r z)]
  have hn:1≤((n+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hd:0<((n+1:ℕ):ℝ):=by positivity
  have hn': ‖((n+1:ℕ):ℂ)‖=((n+1:ℕ):ℝ):=by rw [Complex.norm_natCast]
  rw [hn']
  calc
    _≤4*(r^(n+1)/((n+1:ℕ):ℝ)) := mul_le_mul_of_nonneg_right (circleA_le_four r hr hr1 z) (by positivity)
    _≤_ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).2 (by
      nlinarith [pow_nonneg hr (n+1)])) (by norm_num)

/-- Interior Fourier integral of the entropy kernel. -/
theorem circleA_log_interior (r:ℝ) (hr:0≤r) (hr1:r<1) :
    (∫ z:Circle,circleA r z * Real.log (circleA r z) ∂circleLaw)=2*r^2 := by
  let F:ℕ→Circle→ℝ:=fun n z=> -2*(logTerm r n z).re
  have hsum (z:Circle):HasSum (fun n=>F n z) (circleA r z * Real.log (circleA r z)) := by
    have hz:‖(r:ℂ)*(z:ℂ)‖<1:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,Circle.norm_coe,mul_one]; exact hr1
    have h:= (Complex.hasSum_taylorSeries_neg_log' hz).mul_left (circleA r z:ℂ)
    have h':= (HasSum.mapL Complex.reCLM h).mul_left (-2:ℝ)
    have hrel: Real.log (circleA r z)=2*(Complex.log (1-(r:ℂ)*(z:ℂ))).re := by
      rw [circleA,Complex.normSq_eq_norm_sq,Real.log_pow,Complex.log_re]
      norm_num
    convert h' using 1
    · funext n
      simp [F,logTerm]
    · rw [hrel]
      simp [Complex.mul_re]
      ring
  have hmeas (n:ℕ):AEStronglyMeasurable (F n) circleLaw:=
    (continuous_const.mul (Complex.continuous_re.comp (logTerm_cont r n))).aestronglyMeasurable
  have hbound (n:ℕ) (z:Circle):‖F n z‖≤8*r^(n+1) := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,show |(-2:ℝ)|=2 by norm_num]
    nlinarith [Complex.abs_re_le_norm (logTerm r n z),logTerm_bound r hr hr1.le n z]
  have hs:Summable (fun n:ℕ=>(8:ℝ)*r^(n+1)) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr hr1)).mul_left 8
  have hint (n:ℕ):Integrable (logTerm r n) circleLaw:=
    (logTerm_cont r n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI:=hasSum_integral_of_dominated_convergence (fun n (_:Circle)=>(8:ℝ)*r^(n+1))
    hmeas (fun n=>Eventually.of_forall (hbound n))
    (Eventually.of_forall (fun _=>hs)) (integrable_const _)
    (Eventually.of_forall hsum)
  have hterm (n:ℕ):(∫ z:Circle,F n z ∂circleLaw)=if n=0 then 2*r^2 else 0 := by
    unfold F
    rw [integral_const_mul]
    have hh: (∫ z:Circle,(logTerm r n z).re ∂circleLaw)=(∫ z:Circle,logTerm r n z ∂circleLaw).re :=
      integral_re (hint n)
    rw [hh,logTerm_average]
    by_cases hn:n=0 <;> simp [hn,pow_two,Complex.mul_re] <;> ring
  simp_rw [hterm] at hI
  exact hI.unique (hasSum_ite_eq 0 (2*r^2))

#print axioms circleA_log_interior
end FractalLatent
