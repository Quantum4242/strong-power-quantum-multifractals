import FractalArithmeticLimit
import FractalTimeReturn
import FractalC4Limit
import FractalMatching
noncomputable section
open Finset Classical Filter ProbabilityTheory
open scoped BigOperators Topology
namespace FractalArithmetic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open FractalTimeCLT FractalIIDMoments FractalEmpirical FractalCesaro FractalPhysical FractalProduct FractalSignedLattice FractalLatticeMoment
theorem geometric_nonzero {V:Type*} (q:ℝ) (hq:1<q) (e:V→ℝ)
    (he:∀ i,∃ s a,e i=signedPow q s a) : ∀ i,e i≠0 := by
  intro i
  obtain ⟨s,a,ha⟩:=he i
  rw [ha,signedPow]
  have hq0:0<q:=by linarith
  split_ifs <;> simp [ne_of_gt (pow_pos hq0 a)]

theorem geometric_critical_return {V:Type*} [Fintype V] [DecidableEq V]
    (q:ℝ) (hq:1<q) (e:V→ℝ) (he:∀ i,∃ s a,e i=signedPow q s a)
    (p:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |e j|))
    (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>scalarReturn (prob p) (fun w:Fin n→V=>c n*(∏ i,e (w i)))
       (criticalClock p e c s n)) atTop (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) := by
  apply critical_scalarReturn p e hp hs hv (fun i _=>geometric_nonzero q hq e he i)
    c (fun _=>1-q⁻¹) hc (fun _=>geometric_gap_positive q hq) s
  · intro n w v h
    apply geometric_product_gap q hq e he (c n) (hc n) w v
    exact fun hh=>h ((mul_right_inj' (hc n).ne').mp hh)
  · have h := (polynomial_quarter_exp 0).const_mul (2/(1-q⁻¹))
    simp only [pow_zero,one_mul,mul_zero] at h
    apply h.congr'
    filter_upwards [] with n
    simp [Real.exp_neg,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem c4_geom : ∀ i,∃ s a,FractalC4Gap.c4Lam i=signedPow 3 s a :=
  FractalC4Gap.c4Lam_signed

theorem c4_log_variance :
    variance FractalC4Limit.p (fun j=>Real.log |FractalC4Gap.c4Lam j|) =
      3/16*(Real.log 3)^2 := by
  unfold FractalIIDMoments.variance FractalIIDMoments.mean
  norm_num [FractalC4Limit.p,FractalC4Gap.c4Lam,Fin.sum_univ_succ]
  ring

theorem c4_log_variance_pos :
    0<variance FractalC4Limit.p (fun j=>Real.log |FractalC4Gap.c4Lam j|) := by
  rw [c4_log_variance]
  have h : 0<Real.log 3:=Real.log_pos (by norm_num)
  positivity

theorem c4_critical_scalar (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>scalarReturn (prob FractalC4Limit.p) (fun w:Fin n→Fin 4=>c n*(∏ i,FractalC4Gap.c4Lam (w i)))
      (criticalClock FractalC4Limit.p FractalC4Gap.c4Lam c s n)) atTop
      (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) :=
  geometric_critical_return 3 (by norm_num) _ c4_geom _ (fun i=>(FractalC4Limit.pos i).le)
    FractalC4Limit.mass c4_log_variance_pos c hc s


/-- The C4 strong-power return law on the actual adjacency evolution,
every starting vertex word, any positive time rescaling. -/
theorem c4_critical_physical (x:(n:ℕ)→Fin n→Fin 4) (c:ℕ→ℝ) (hc:∀ n,0<c n) (s:ℝ):
    Tendsto (fun n=>letI : DecidableEq (Fin n) := Classical.decEq _; avg (fun t=>(Complex.normSq (CyclePilotMatrix.evolution
      (strongAdj (K:=Fin n) (1+CyclePilotMatrix.cycle4Adj)) (c n*t) (x n) (x n)):ℂ))
        (criticalClock FractalC4Limit.p FractalC4Gap.c4Lam c s n))
    atTop (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) := by
  apply (c4_critical_scalar c hc s).congr'
  filter_upwards [] with n
  unfold scalarReturn
  congr 1
  funext t
  have hh := physical_amp (K:=Fin n) _ _ _ FractalSwitch.square_basis (c n*t) (x n) (x n)
  have he := congrArg (fun z:ℂ=>(Complex.normSq z:ℂ)) hh
  refine Eq.trans ?_ he.symm
  simp only [amplitude,FractalPhysical.energy,scaled_phase,←mul_assoc,←sum_mul]
  change Complex.ofReal (Complex.normSq _) = Complex.ofReal (Complex.normSq _)
  congr 1
  simp only [←Complex.sq_norm,norm_mul,phase_norm,mul_one]
  apply congrArg (fun z:ℂ=>‖z‖^2)
  apply Finset.sum_congr (Finset.ext (fun _=>by simp))
  intro w hw
  rw [c4_ampCoeff_return n (x n)]
  rfl

#print axioms c4_critical_physical
#print axioms geometric_critical_return
#print axioms c4_log_variance
#print axioms c4_critical_scalar
end FractalArithmetic
