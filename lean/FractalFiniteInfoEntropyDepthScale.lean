import FractalFiniteInfoEntropyWordJoint
import FractalArithmeticGroupedPoly

noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice
open FractalFourierCube FractalLatticeMoment
set_option backward.isDefEq.respectTransparency false
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] {r:ℕ}

theorem wordLevel_depth_scale (E:V→ℝ) (b:V→ℂ) (hb:∑ i,law b i=1)
    (a:V→Label r) (hfull:Full (law b) a)
    (f:Multiplicative (Label r)→*ℝ) (hf:Function.Injective f) (c:ℝ) (hc:c≠0)
    (he:∀ i,law b i≠0 → E i=c*f (Multiplicative.ofAdd (a i)))
    (depth:ℕ→ℕ) (η:ℝ) (hη:0<η)
    (hdepth:Tendsto depth atTop atTop)
    (hratio:Tendsto (fun n=>(depth n:ℝ)/n) atTop (𝓝 η)) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ n in atTop,
      (∑ i,Complex.normSq (wordLevelAmp E b (depth n) i)^2≤Real.exp (C-(r:ℝ)/2*Real.log n)) ∧
      entropy (fun i=>Complex.normSq (wordLevelAmp E b (depth n) i))≤(r:ℝ)/2*Real.log n+C := by
  obtain ⟨C,hC,h⟩:=wordLevel_scale E b hb a hfull f hf c hc he
  refine ⟨C+(r:ℝ)/2*(|Real.log η|+1),by positivity,?_⟩
  have hl: Tendsto (fun n=>Real.log ((depth n:ℝ)/n)) atTop (𝓝 (Real.log η)):=hratio.log hη.ne'
  filter_upwards [hdepth.eventually h,hdepth.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    hl.abs.eventually (gt_mem_nhds (lt_add_one _))] with n hn hdn hn0 hlog
  have hdn':0<(depth n:ℝ):=by exact_mod_cast hdn
  have hn':0<(n:ℝ):=by exact_mod_cast hn0
  rw [Real.log_div hdn'.ne' hn'.ne'] at hlog
  have he' := abs_le.mp hlog.le
  have hr:0≤(r:ℝ)/2:=by positivity
  constructor
  · apply hn.1.trans
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left he'.1 hr
    linarith
  · have h:=mul_le_mul_of_nonneg_left he'.2 hr
    linarith [hn.2]

lemma wordLevel_logcard (E:V→ℝ) (depth:ℕ→ℕ) (hdepth:∀ n,depth n≤n) :
    ∀ᶠ n in atTop,Real.log (Fintype.card (wordLevels E (depth n)):ℝ)/Real.log n≤2*Fintype.card V := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1<n))
  apply (div_le_iff₀ hlog).2
  have hcard:=wordLevel_card E (depth n)
  have hpos:0<(Fintype.card (wordLevels E (depth n)):ℝ):=by
    letI : Nonempty (wordLevels E (depth n)) := ⟨FractalDensityMarginals.label (FractalPhysical.energy E)
      (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
    exact_mod_cast Fintype.card_pos
  have hcast : (Fintype.card (wordLevels E (depth n)):ℝ)≤((n:ℝ)+1)^Fintype.card V := by
    exact_mod_cast hcard.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hdepth n) 1) _)
  have h1:=Real.log_le_log hpos hcast
  rw [Real.log_pow] at h1
  have h2:=Real.log_le_log (show 0<(n:ℝ)+1 by positivity) (show (n:ℝ)+1≤(n:ℝ)^2 by
    have hn':(2:ℝ)≤n:=by exact_mod_cast hn
    nlinarith)
  rw [Real.log_pow] at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))).trans_eq (by push_cast; ring))

lemma gamma_mono_depth (C:ℝ) (hC:0≤C) (m n:ℕ) (h:m≤n) : gamma C n≤gamma C m := by
  unfold gamma
  apply Real.exp_le_exp.mpr
  have hlog:=Real.log_le_log (show 0<(m:ℝ)+1 by positivity)
    (by exact_mod_cast Nat.add_le_add_right h 1 : (m:ℝ)+1≤(n:ℝ)+1)
  nlinarith [mul_le_mul_of_nonneg_left hlog hC]

/-- Smooth clock arithmetic error after actual polynomial grouping
vanishes on the log entropy scale if the fixed log margin times the
observation normalization eventually dominates the quarter-root clock.
No rate is imposed on the CLT. -/
theorem wordLevel_kernel_error (E:V→ℝ) (depth:ℕ→ℕ) (hdepth:∀ n,depth n≤n)
    (C G m:ℝ) (hC:0≤C) (scale:ℕ→ℝ)
    (hscale:∀ᶠ n:ℕ in atTop,Real.sqrt (Real.sqrt n)≤scale n*m) :
    Tendsto (fun n=>entropyError (Fintype.card (wordLevels E (depth n)))
      (logKernelError C (gamma G n) (scale n) m)/Real.log n) atTop (𝓝 0) := by
  let d:=fun n=> (Fintype.card (wordLevels E (depth n)):ℝ)
  let ε:=fun n=>logKernelError C (gamma G n) (scale n) m
  let δ:=fun n=>d n^3*ε n
  have hδ : Tendsto δ atTop (𝓝 0):=by
    have h:= (polynomial_gamma_max G (3*Fintype.card V)).const_mul C
    rw [mul_zero] at h
    apply squeeze_zero' _ _ h
    · exact Eventually.of_forall fun n=>mul_nonneg (by positivity) (le_trans (by positivity) (le_max_left _ _))
    · filter_upwards [hscale] with n hn
      have hcard:=wordLevel_card E (depth n)
      have hcast : d n≤((n:ℝ)+1)^Fintype.card V := by
        dsimp [d]
        exact_mod_cast hcard.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hdepth n) 1) _)
      have hfast:ε n≤C*max (2*Real.exp (-Real.sqrt (Real.sqrt n))) (2/(gamma G n*Real.exp (Real.sqrt (Real.sqrt n)))):=by
        unfold ε logKernelError
        rw [mul_max_of_nonneg _ _ hC]
        apply max_le_max
        · have hh:=Real.exp_le_exp.mpr (neg_le_neg hn)
          calc
            (2*C)*Real.exp (-scale n*m) ≤ (2*C)*Real.exp (-Real.sqrt (Real.sqrt n)) :=
              mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hh) (by positivity)
            _ = C*(2*Real.exp (-Real.sqrt (Real.sqrt n))) := by ring
        · rw [←mul_div_assoc]
          have hh:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hn) (gamma_pos G n).le
          calc
            _≤C/(gamma G n*Real.exp (Real.sqrt (Real.sqrt n))):=
              div_le_div_of_nonneg_left hC (mul_pos (gamma_pos G n) (Real.exp_pos _)) hh
            _≤_:=div_le_div_of_nonneg_right (by linarith) (mul_nonneg (gamma_pos G n).le (Real.exp_pos _).le)
      have hpow: d n^3≤((n:ℝ)+1)^(3*Fintype.card V):=by
        rw [mul_comm 3, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hcast _
      change d n^3*ε n≤_
      have hh:=mul_le_mul hpow hfast (le_trans (by positivity) (le_max_left _ _)) (by positivity)
      exact hh.trans_eq (by ring)
  have hlog:=wordLevel_logcard E depth hdepth
  have hδsqrt:=Real.continuous_sqrt.continuousAt.tendsto.comp hδ
  rw [Real.sqrt_zero] at hδsqrt
  have hs1: Tendsto (fun n=>2*Real.sqrt (δ n)/Real.log n) atTop (𝓝 0):=by
    have :=hδsqrt.const_mul 2
    rw [mul_zero] at this
    exact this.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs2 : Tendsto (fun n=>δ n*(Real.log (d n)+1)/Real.log n) atTop (𝓝 0) := by
    have hb := hδ.const_mul (2*(Fintype.card V:ℝ)+1)
    rw [mul_zero] at hb
    apply squeeze_zero' _ _ hb
    · filter_upwards [eventually_gt_atTop 1] with n hn
      have hn' : 0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn)
      letI : Nonempty (wordLevels E (depth n)) := ⟨FractalDensityMarginals.label (FractalPhysical.energy E)
        (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
      have hlogd:0≤Real.log (d n):=Real.log_nonneg (by dsimp [d]; exact_mod_cast Fintype.card_pos)
      have hδn:0≤δ n:=mul_nonneg (by positivity) (le_trans (by positivity) (le_max_left _ _))
      positivity
    · filter_upwards [hlog, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with n hn hn1
      change 1≤Real.log (n:ℝ) at hn1
      have hn':0<Real.log (n:ℝ):=by linarith
      have hδn:0≤δ n:=mul_nonneg (by positivity) (le_trans (by positivity) (le_max_left _ _))
      rw [mul_div_assoc,add_div]
      have hinv:1/Real.log (n:ℝ)≤1:=(div_le_iff₀ hn').2 (by linarith)
      exact (mul_le_mul_of_nonneg_left (add_le_add hn hinv) hδn).trans_eq (by ring)
  have h:=hs1.add hs2
  rw [zero_add] at h
  apply h.congr
  intro n
  unfold entropyError
  rw [add_div]

#print axioms wordLevel_depth_scale
#print axioms wordLevel_logcard
#print axioms gamma_mono_depth
#print axioms wordLevel_kernel_error
end FractalFiniteInfoEntropy
