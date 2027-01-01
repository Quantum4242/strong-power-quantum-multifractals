import FractalRankReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Finite characteristic-function peak geometry and exact quadratic
covariance with a global quartic remainder. These supply the local
kernel estimates for the multiplicative-spectrum local limit. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate
namespace FractalCharacteristicPeak
open FractalCesaro
variable {S:Type*} [Fintype S]

theorem mean_square_loss (p:S→ℝ) (z:S→ℂ) (hs:∑ i,p i=1)
    (hz:∀ i,Complex.normSq (z i)=1) :
    let m:=∑ i,(p i:ℂ)*z i
    1-Complex.normSq m=∑ i,p i*Complex.normSq (z i-m) := by
  let m:=∑ i,(p i:ℂ)*z i
  change 1-Complex.normSq m=∑ i,p i*Complex.normSq (z i-m)
  have hmR:m.re=∑ i,p i*(z i).re:=by simp [m,Complex.re_sum,Complex.mul_re]
  have hmI:m.im=∑ i,p i*(z i).im:=by simp [m,Complex.im_sum,Complex.mul_im]
  have h (i:S):p i*Complex.normSq (z i-m)=
      p i*(1+Complex.normSq m)-2*(p i*(z i).re*m.re+p i*(z i).im*m.im) := by
    rw [←hz i]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  rw [show (∑ i,p i*Complex.normSq (z i-m))=
      ∑ i,(p i*(1+Complex.normSq m)-2*(p i*(z i).re*m.re+p i*(z i).im*m.im))
      from sum_congr rfl fun i _=>h i]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [hs,←hmR,←hmI]
  simp only [Complex.normSq_apply]
  ring

/-- Unit modulus peaks are exactly the phases synchronized on positive
spectral support. There is no assumption of independence of labels. -/
theorem mean_peak_iff (p:S→ℝ) (z:S→ℂ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hz:∀ i,Complex.normSq (z i)=1) :
    Complex.normSq (∑ i,(p i:ℂ)*z i)=1 ↔
      ∀ i j,0<p i→0<p j→z i=z j := by
  let m:=∑ i,(p i:ℂ)*z i
  have hl:=mean_square_loss p z hs hz
  change 1-Complex.normSq m=∑ i,p i*Complex.normSq (z i-m) at hl
  constructor
  · intro he i j hi hj
    change Complex.normSq m=1 at he
    have hsum:∑ k,p k*Complex.normSq (z k-m)=0:=by rw [←hl,he,sub_self]
    have hterm (k:S) (hk:0<p k):z k=m:=by
      have h0: p k*Complex.normSq (z k-m)=0:=
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _=>mul_nonneg (hp v) (Complex.normSq_nonneg _))).mp hsum k (mem_univ k)
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hk.ne'))
    exact (hterm i hi).trans (hterm j hj).symm
  · intro hsync
    obtain ⟨i,hi⟩ : ∃ i,0<p i := by
      by_contra! h
      have hzero (i:S):p i=0:=le_antisymm (h i) (hp i)
      simp [hzero] at hs
    have hm:m=z i:=by
      unfold m
      calc
        _=∑ j,(p j:ℂ)*z i:=by
          apply sum_congr rfl
          intro j hj
          rcases lt_or_eq_of_le (hp j) with h|h
          · rw [hsync i j hi h]
          · simp [←h]
        _=z i:=by rw [←sum_mul,←Complex.ofReal_sum,hs,Complex.ofReal_one,one_mul]
    change Complex.normSq m=1
    rw [hm,hz]

theorem mean_normSq_le_one (p:S→ℝ) (z:S→ℂ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hz:∀ i,Complex.normSq (z i)=1) :
    Complex.normSq (∑ i,(p i:ℂ)*z i)≤1 := by
  have hh:=mean_square_loss p z hs hz
  have hn:=Finset.sum_nonneg (s:=univ) (fun i _=>mul_nonneg (hp i)
    (Complex.normSq_nonneg (z i-∑ j,(p j:ℂ)*z j)))
  dsimp only at hh
  linarith

theorem phase_real (f t:ℝ) : (phase f t).re=Real.cos (f*t) := by
  unfold phase
  rw [Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im]

def directionVariance (p f:S→ℝ) : ℝ :=
    (∑ i,∑ j,p i*p j*(f i-f j)^2)/2

def directionalWave (p f:S→ℝ) (t:ℝ) : ℂ :=
    amplitude f (fun i=>(p i:ℂ)) t

theorem cosine_loss (p f:S→ℝ) (hs:∑ i,p i=1) (t:ℝ) :
    1-Complex.normSq (directionalWave p f t)=
      ∑ i,∑ j,p i*p j*(1-Real.cos ((f i-f j)*t)) := by
  have h:=congrArg Complex.re (amplitude_sq f (fun i=>(p i:ℂ)) t)
  simp only [Complex.ofReal_re,Complex.re_sum,coeff,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero,Complex.ofReal_re,phase_real] at h
  unfold directionalWave
  rw [h]
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp [hs]

theorem variance_nonneg (p f:S→ℝ) (hp:∀ i,0≤p i) :
    0≤directionVariance p f :=
  div_nonneg (sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)) (by norm_num)

theorem variance_zero_iff (p f:S→ℝ) (hp:∀ i,0≤p i) :
    directionVariance p f=0 ↔ ∀ i j,0<p i→0<p j→f i=f j := by
  unfold directionVariance
  constructor
  · intro he i j hi hj
    have hsum:∑ i,∑ j,p i*p j*(f i-f j)^2=0:=by linarith
    have he1 := (sum_eq_zero_iff_of_nonneg (fun i _=>sum_nonneg fun j _=>
      mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _))).mp hsum i (mem_univ i)
    have he2 := (sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (mul_nonneg (hp i) (hp j))
      (sq_nonneg _))).mp he1 j (mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he2).resolve_left (mul_ne_zero hi.ne' hj.ne')))
  · intro h
    have he:(∑ i,∑ j,p i*p j*(f i-f j)^2)=0:=by
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      rcases lt_or_eq_of_le (hp i) with hi|hi
      · rcases lt_or_eq_of_le (hp j) with hj|hj
        · simp [h i j hi hj]
        · simp [←hj]
      · simp [←hi]
    rw [he,zero_div]

/-- Global quartic error for the cosine loss, from the existing precise
sine remainder and the half-angle identity. -/
theorem cosine_quartic (s:ℝ) : |(1-Real.cos s)-s^2/2|≤s^4/24 := by
  let t:=s/2
  have ht:s=2*t:=by dsimp [t]; ring
  have hcos:Real.cos s=1-2*Real.sin t^2:=by rw [ht,Real.cos_two_mul_eq_one_sub]
  have h1:|Real.sin t-t|≤|t|^3/6:=by
    simpa [abs_sub_comm] using Real.abs_sub_sin_le t
  have h2:|Real.sin t+t|≤2*|t|:=by
    have hh:=abs_add_le (Real.sin t) t
    linarith [Real.abs_sin_le_abs (x:=t)]
  have he: (1-Real.cos s)-s^2/2=2*((Real.sin t-t)*(Real.sin t+t)):=by
    rw [hcos]
    dsimp [t]
    ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  have hb:=mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  calc
    _≤2*(|t|^3/6*(2*|t|)):=by nlinarith
    _=|t|^4*(2/3):=by ring
    _=s^4/24:=by
      rw [show |t|^4=(|t|^2)^2 by ring,sq_abs]
      dsimp [t]
      ring

def fourthMoment (p f:S→ℝ) : ℝ :=
   (∑ i,∑ j,p i*p j*(f i-f j)^4)/24

/-- The entire phase-loss function has an explicit quartic error around
its quadratic covariance kernel; the estimate is uniform in the real
parameter and does not require generic or nondegenerate frequencies. -/
theorem directional_quadratic_remainder (p f:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (t:ℝ) :
    |(1-Complex.normSq (directionalWave p f t))-directionVariance p f*t^2|≤
       fourthMoment p f*t^4 := by
  rw [cosine_loss p f hs]
  have he : directionVariance p f*t^2 =
      ∑ i,∑ j,p i*p j*(((f i-f j)*t)^2/2) := by
    unfold directionVariance
    rw [div_mul_eq_mul_div]
    simp only [Finset.sum_mul,Finset.sum_div]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  rw [he,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib,←mul_sub]
  calc
    _≤∑ i,|∑ j,p i*p j*((1-Real.cos ((f i-f j)*t))-((f i-f j)*t)^2/2)| :=
       Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,∑ j,|p i*p j*((1-Real.cos ((f i-f j)*t))-((f i-f j)*t)^2/2)| :=
       sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,∑ j,p i*p j*(((f i-f j)*t)^4/24) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (mul_nonneg (hp i) (hp j))]
      exact mul_le_mul_of_nonneg_left (cosine_quartic _) (mul_nonneg (hp i) (hp j))
    _=_:=by
      unfold fourthMoment
      rw [div_mul_eq_mul_div]
      simp only [Finset.sum_mul,Finset.sum_div]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring

theorem directionVariance_eq_covariance (p f:S→ℝ) (hs:∑ i,p i=1) :
    directionVariance p f=(∑ i,p i*f i^2)-(∑ i,p i*f i)^2 := by
  unfold directionVariance
  have h (i j:S):p i*p j*(f i-f j)^2=
      (p i*f i^2)*p j+p i*(p j*f j^2)-2*((p i*f i)*(p j*f j)):=by ring
  simp_rw [h,sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [hs]
  ring

section Spectral
open FractalRankReturn FractalHaar FractalRowLimit
variable {V:Type*} [Fintype V] [DecidableEq V]

/-- The actual normalized quantum return kernel peaks precisely on phase
characters constant over the visible spectral support. -/
theorem spectral_peak_iff (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) (g:space hB.eigenvalues) :
    Complex.normSq (characteristic B hB x g)=1 ↔
    ∀ i j,0<visibleLaw B hB x i→0<visibleLaw B hB x j→(g.2.1 i:ℂ)=(g.2.1 j:ℂ) := by
  exact mean_peak_iff (visibleLaw B hB x) _ (visibleLaw_nonneg B hB x)
      (visibleLaw_sum B hB x hw) (fun i=>Circle.normSq_coe _)

theorem spectral_character_le_one (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    (hw:0<weight B hB x) (g:space hB.eigenvalues) :
    Complex.normSq (characteristic B hB x g)≤1 :=
  mean_normSq_le_one (visibleLaw B hB x) _ (visibleLaw_nonneg B hB x)
      (visibleLaw_sum B hB x hw) (fun i=>Circle.normSq_coe _)
end Spectral


#print axioms mean_square_loss
#print axioms mean_peak_iff
#print axioms mean_normSq_le_one
#print axioms phase_real
#print axioms cosine_loss
#print axioms variance_nonneg
#print axioms variance_zero_iff
#print axioms cosine_quartic
#print axioms directional_quadratic_remainder
#print axioms directionVariance_eq_covariance
#print axioms spectral_peak_iff
#print axioms spectral_character_le_one
end FractalCharacteristicPeak
