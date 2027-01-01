import FractalFiniteInfoRenyiTwoCuts
import FractalFiniteInfoRenyiScalar
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy FractalPurity FractalCesaro FractalFiniteInfo FractalWindowKernel
variable {S R I J:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype R] [DecidableEq R] [Nonempty R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def pureRenyi (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ) :=
  renyi (reduced_hermitian E F a b t).eigenvalues α

lemma pure_eigen_sum (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1):
    ∑ i,(reduced_hermitian E F a b t).eigenvalues i=1:=by
  apply eigenvalues_sum_one
  unfold Matrix.trace Matrix.diag
  simp_rw [reduced_diagonal E F a b t hb]
  rw [←Complex.ofReal_sum,ha,Complex.ofReal_one]

lemma pureMoment_pos (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1):
    0<pureMoment E F a b t α:=
  moment_pos _ (Matrix.eigenvalues_self_mul_conjTranspose_nonneg _) (pure_eigen_sum E F a b t ha hb) _

lemma pureMoment_two (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ):
    pureMoment E F a b t 2=(purity E F a b t).re:=by
  have h:=trace_square (reduced E F a b t) (reduced_hermitian E F a b t)
  rw [trace_square_purity _ (reduced_hermitian E F a b t)] at h
  change purity E F a b t = _ at h
  apply_fun Complex.re at h
  simp only [Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re] at h
  unfold pureMoment moment
  simpa only [Real.rpow_two] using h.symm

lemma pureRenyi_nonneg (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hα:0<α) (hne:α≠1):0≤pureRenyi E F a b t α:=
  renyi_nonneg _ (Matrix.eigenvalues_self_mul_conjTranspose_nonneg _) (pure_eigen_sum E F a b t ha hb) α hα hne

lemma pureRenyi_upper (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hα:0<α) (hne:α≠1):pureRenyi E F a b t α≤renyi (fun i=>Complex.normSq (a i)) α:=by
  have ht:(reduced E F a b t).trace=1:=by
    unfold Matrix.trace Matrix.diag
    simp_rw [reduced_diagonal E F a b t hb]
    rw [←Complex.ofReal_sum,ha,Complex.ofReal_one]
  have h:=diagonal_renyi _ (reduced_hermitian E F a b t) (Matrix.eigenvalues_self_mul_conjTranspose_nonneg _) ht α hα hne
  simpa only [pureRenyi,reduced_diagonal E F a b t hb,Complex.ofReal_re] using h

theorem pureRenyi_fast_rectangle (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α:ℝ)
    (f:S→I) (g:R→J) (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hf:∀ i,0<partMass a f i) (hg:∀ j,0<partMass b g j) (hα:0<α) (hlt:α<1)
    (i:I) (j:J):
    -Real.log (purity E F (partAmp a f i) (partAmp b g j) t).re+
      Real.log (partMass a f i*partMass b g j)/(1-α)≤pureRenyi E F a b t α:=by
  let a':=partAmp a f i
  let b':=partAmp b g j
  have ha':∑ i,Complex.normSq (a' i)=1:=partAmp_norm a f i (hf i)
  have hb':∑ j,Complex.normSq (b' j)=1:=partAmp_norm b g j (hg j)
  have h₁: -Real.log (purity E F a' b' t).re≤pureRenyi E F a' b' t α:=
    (actual_entropy_bounds E F a' b' t ha' hb').1.trans
      (entropy_le_low_renyi _ (Matrix.eigenvalues_self_mul_conjTranspose_nonneg _) (pure_eigen_sum E F a' b' t ha' hb') α hα hlt)
  have h₂:=pureMoment_rectangle_low E F a b t α f g ha hb hf hg hα hlt.le i j
  have hlog:=Real.log_le_log (mul_pos (mul_pos (hf i) (hg j)) (pureMoment_pos E F a' b' t α ha' hb')) h₂
  rw [Real.log_mul (mul_pos (hf i) (hg j)).ne' (pureMoment_pos E F a' b' t α ha' hb').ne'] at hlog
  have h₃ := div_le_div_of_nonneg_right hlog (sub_nonneg.mpr hlt.le)
  change (Real.log (partMass a f i*partMass b g j)+Real.log (pureMoment E F a' b' t α))/(1-α)≤pureRenyi E F a b t α at h₃
  rw [add_div] at h₃
  change -Real.log (purity E F a' b' t).re+Real.log (partMass a f i*partMass b g j)/(1-α)≤_
  change -Real.log (purity E F a' b' t).re≤Real.log (pureMoment E F a' b' t α)/(1-α) at h₁
  linarith

/-- Coherent rectangles have large local purity, using the exact quartic
phase sum rather than singular-value perturbation. -/
theorem slow_purity_lower (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t δ:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hslow:∀ i j,a i≠0→b j≠0→|E i*F j*t|≤δ):
    1-4*δ≤(purity E F a b t).re:=by
  rw [purity_quad,Complex.re_sum]
  have hphase (x:GapQuad S R) (hx:0<qMass a b x):1-4*δ≤(phase (qGap E F x) t).re:=by
    have ha₁:a x.1.1≠0:=by intro h; simp [qMass,h] at hx
    have ha₂:a x.1.2≠0:=by intro h; simp [qMass,h] at hx
    have hb₁:b x.2.1≠0:=by intro h; simp [qMass,h] at hx
    have hb₂:b x.2.2≠0:=by intro h; simp [qMass,h] at hx
    have hh:|qGap E F x*t|≤4*δ:=by
      unfold qGap
      rw [show (E x.1.1-E x.1.2)*(F x.2.1-F x.2.2)*t =
        E x.1.1*F x.2.1*t+ -(E x.1.1*F x.2.2*t)+ -(E x.1.2*F x.2.1*t)+E x.1.2*F x.2.2*t by ring]
      calc
        _ ≤ _ :=abs_add_le _ _
        _ ≤ |E x.1.1*F x.2.1*t|+|-(E x.1.1*F x.2.2*t)|+|-(E x.1.2*F x.2.1*t)|+|E x.1.2*F x.2.2*t|:=by
          linarith [abs_add_le (E x.1.1*F x.2.1*t+ -(E x.1.1*F x.2.2*t)) (-(E x.1.2*F x.2.1*t)),
            abs_add_le (E x.1.1*F x.2.1*t) (-(E x.1.1*F x.2.2*t))]
        _ ≤ _ :=by simp only [abs_neg]; linarith [hslow _ _ ha₁ hb₁,hslow _ _ ha₁ hb₂,hslow _ _ ha₂ hb₁,hslow _ _ ha₂ hb₂]
    have hnorm:|((phase (qGap E F x) t)-1).re|≤4*δ:=
      (Complex.abs_re_le_norm _).trans ((phase_sub_one_le _ _).trans hh)
    simp only [Complex.sub_re,Complex.one_re] at hnorm
    linarith [neg_abs_le ((phase (qGap E F x) t).re-1)]
  calc
    _ = ∑ x:GapQuad S R,qMass a b x*(1-4*δ):=by rw [←sum_mul,qMass_sum a b ha hb,one_mul]
    _ ≤ _ :=by
      apply sum_le_sum
      intro x _
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      by_cases hx:0<qMass a b x
      · exact mul_le_mul_of_nonneg_left (hphase x hx) hx.le
      · have hz:qMass a b x=0:=le_antisymm (not_lt.mp hx) (qMass_nonneg _ _ _)
        simp [hz]

theorem pureRenyi_slow_rectangle (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t α δ:ℝ)
    (f:S→I) (g:R→J) (ha:∑ i,Complex.normSq (a i)=1)
    (hf:∀ i,0<partMass a f i) (hg:∀ j,0<partMass b g j) (hα:1<α)
    (i:I) (j:J) (hδ:δ<1/4)
    (hslow:∀ x y,f x=i → g y=j → |E x*F y*t|≤δ)
    (hb:∑ j,Complex.normSq (b j)=1):
    pureRenyi E F a b t α ≤ α/(α-1)*(-Real.log ((partMass a f i*partMass b g j)^2*(1-4*δ))) :=by
  have h:=pureMoment_rectangle_high E F a b t 2 f g ha hf hg (by norm_num) i j
  rw [pureMoment_two,pureMoment_two,Real.rpow_two] at h
  have hh:=slow_purity_lower E F (partAmp a f i) (partAmp b g j) t δ
    (partAmp_norm a f i (hf i)) (partAmp_norm b g j (hg j))
    (fun x y hx hy=>hslow x y (partAmp_visible _ _ _ _ hx) (partAmp_visible _ _ _ _ hy))
  have hL:0<(partMass a f i*partMass b g j)^2*(1-4*δ):=mul_pos (sq_pos_of_pos (mul_pos (hf i) (hg j))) (by linarith)
  have hP: (partMass a f i*partMass b g j)^2*(1-4*δ)≤(purity E F a b t).re:=
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans h
  exact (actual_renyi_bounds E F a b t α ha hb hα).1.trans
     (mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hL hP)) (div_nonneg (by linarith) (by linarith)))

#print axioms pureRenyi_fast_rectangle
#print axioms slow_purity_lower
#print axioms pureRenyi_slow_rectangle
end FractalFiniteInfoEntropy
