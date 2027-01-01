import FractalFiniteInfoRenyiPhysicalHigh
import FractalFiniteInfoRenyiWordSpectral
import FractalFiniteInfoRenyiWordGrouping
import FractalFiniteInfoRenyiWordError
import FractalFiniteInfoEntropyNormalSum
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments FractalOverlap FractalPurity FractalPairEntropy
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] {r:ℕ}

def pureOrder {S R:Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R] [DecidableEq R] [Nonempty R]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t q:ℝ):ℝ:=
  if q=1 then pureEntropy E F a b t else pureRenyi E F a b t q

theorem strongWord_pure_log
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume) (E:V→ℝ) (b:V→ℂ)
    (m σ s G:ℝ) (scale:ℕ→ℝ) (A B:ℕ→ℕ) (η θ α β q:ℝ)
    (hE:∀ i,E i≠0) (hσ:0<σ) (hs:∀ n,0<scale n) (hG:0≤G)
    (hα:0<α) (hβ:0<β) (hαβ:α^2+β^2=1) (hη:0<η) (hθ:0<θ) (hq:0<q)
    (hb:∑ i,Complex.normSq (b i)=1)
    (h0:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/σ)=0)
    (h1:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/σ)^2=1)
    (hdepthA:Tendsto A atTop atTop) (hdepthB:Tendsto B atTop atTop)
    (hAB:∀ n,A n+B n=n)
    (hηlim:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η))
    (hθlim:Tendsto (fun n=>(B n:ℝ)/n) atTop (𝓝 θ))
    (hcutA:Tendsto (fun n=>σ*Real.sqrt (A n:ℝ)/scale n) atTop (𝓝 α))
    (hcutB:Tendsto (fun n=>σ*Real.sqrt (B n:ℝ)/scale n) atTop (𝓝 β))
    (hscale:∀ u:ℝ,0<u → ∀ᶠ n:ℕ in atTop,Real.sqrt (Real.sqrt n)≤scale n*u)
    (hgap:∀ n (u v:Fin n→V),energy E u≠energy E v →
      gamma G n*max |energy E u| |energy E v|≤|energy E u-energy E v|)
    (v:V→Label r) (hv:Full (law b) v) (decode:Multiplicative (Label r)→*ℝ)
    (hdecode:Function.Injective decode) (c0:ℝ) (hc0:c0≠0)
    (hlabel:∀ i,law b i≠0 → E i=c0*decode (Multiplicative.ofAdd (v i))) :
    let d:ℝ:=r/2
    let L:=if q<1 then d else if q=1 then d*((stdGauss:Measure ℝ).real (Ioi (-s))) else 0
    let H:=fun n t=>pureOrder (energy (K:=Fin (A n)) E) (energy (K:=Fin (B n)) E)
      (wordAmp b) (wordAmp b) (wordCritClock m s scale n*t) q/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>L) ∧ Tendsto (fun n=>∫ t,H n t ∂ν) atTop (𝓝 L):=by
  dsimp only
  letI : ∀ n,Nonempty (wordLevels E (A n)) := fun n=>⟨label (energy E) (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  letI : ∀ n,Nonempty (wordLevels E (B n)) := fun n=>⟨label (energy E) (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  let T:=wordCritClock m s scale
  let X:=wordCritLog E m scale A
  let Y:=wordCritLog E m scale B
  let d:ℝ:=r/2
  let EA:=fun n=>wordLevelEnergy E (A n)
  let EB:=fun n=>wordLevelEnergy E (B n)
  let a:=fun n=>wordLevelAmp E b (A n)
  let b' :=fun n=>wordLevelAmp E b (B n)
  have hA:∀ n,A n≤n:=fun n=>by have:=hAB n; omega
  have hB:∀ n,B n≤n:=fun n=>by have:=hAB n; omega
  obtain ⟨CA,hCA,hscaleA⟩:=wordLevel_depth_scale E b hb v hv decode hdecode c0 hc0 hlabel A η hη hdepthA hηlim
  obtain ⟨CB,hCB,hscaleB⟩:=wordLevel_depth_scale E b hb v hv decode hdecode c0 hc0 hlabel B θ hθ hdepthB hθlim
  have hX:=groupedWordLog_CLT E b m σ scale A α hE hσ hs hb h0 h1 hdepthA hcutA
  have hY:=groupedWordLog_CLT E b m σ scale B β hE hσ hs hb h0 h1 hdepthB hcutB
  have hT:∀ n,0<T n:=fun _=>Real.exp_pos _
  have hsc:Tendsto scale atTop atTop:=by
    apply tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [hscale 1 one_pos] with n hn
    simpa using hn
  have hd:0≤d:=by positivity
  have ha:∀ n,∑ i,Complex.normSq (a n i)=1:=fun n=>wordLevelAmp_norm E b (A n) hb
  have hb':∀ n,∑ i,Complex.normSq (b' n i)=1:=fun n=>wordLevelAmp_norm E b (B n) hb
  have hlog:=wordCritLog_product E hE m s scale hs A B hAB
  have hgapA (n:ℕ) (i j:wordLevels E (A n)) (hij:EA n i≠EA n j):=
    wordLevel_gap E G hG hgap (A n) n (hA n) i j (fun he=>hij (congrArg _ he))
  have hgapB (n:ℕ) (i j:wordLevels E (B n)) (hij:EB n i≠EB n j):=
    wordLevel_gap E G hG hgap (B n) n (hB n) i j (fun he=>hij (congrArg _ he))
  have hR:∀ C≥0,∀ u>0,∀ᶠ n in atTop,C/(gamma G n*gamma G n*Real.exp (scale n*u))≤Real.exp (-d*Real.log (nreal n)):=
    fun C hC u hu=>word_gap_error G d C u hC hd scale (hscale u hu)
  have hcard:∀ᶠ n in atTop,Real.log (Fintype.card (wordLevels E (A n)):ℝ)≤(2*Fintype.card V:ℝ)*Real.log (nreal n)+0:=by
    filter_upwards [wordLevel_logcard E A hA,eventually_gt_atTop 1] with n hn hn1
    have hpos:0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn1)
    have he:Real.log (n:ℝ)≤Real.log (nreal n):=Real.log_le_log (by exact_mod_cast (by omega:0<n)) (by unfold nreal; linarith)
    exact ((div_le_iff₀ hpos).1 hn).trans (by simp; gcongr)
  let q0:=if q<1 then q else (1/2:ℝ)
  have hq0:0<q0:=by unfold q0; split_ifs <;> positivity
  have hq01:q0<1:=by unfold q0; split_ifs <;> linarith
  obtain ⟨CR,hCR,hSpec⟩:=wordLevel_renyi_bound E b hb v decode hdecode c0 hc0 hlabel q0 hq0 hq01
  let C:=max (max CA CR) (max (Real.exp (CA+d*Real.log 3)) (Real.exp (CB+d*Real.log 3)))
  have hC:0≤C:=le_trans hCA ((le_max_left _ _).trans (le_max_left _ _))
  have hLog:∀ᶠ n:ℕ in atTop,Real.log (nreal n)≤Real.log n+Real.log 3:=by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
    rw [←Real.log_mul hp.ne' (by norm_num: (3:ℝ)≠0)]
    have h:(1:ℝ)≤n:=by exact_mod_cast hn
    exact Real.log_le_log (nreal_pos n) (by unfold nreal; linarith)
  have hcolA:∀ᶠ n in atTop,∑ i,Complex.normSq (a n i)^2≤C*Real.exp (-d*Real.log (nreal n)):=by
    filter_upwards [hscaleA,hLog] with n hn hL
    apply hn.1.trans
    have hh:CA-d*Real.log n≤CA+d*Real.log 3+(-d*Real.log (nreal n)):=by nlinarith [mul_le_mul_of_nonneg_left hL hd]
    have h:=Real.exp_le_exp.mpr hh
    rw [Real.exp_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_nonneg _))
  have hcolB:∀ᶠ n in atTop,∑ i,Complex.normSq (b' n i)^2≤C*Real.exp (-d*Real.log (nreal n)):=by
    filter_upwards [hscaleB,hLog] with n hn hL
    apply hn.1.trans
    have hh:CB-d*Real.log n≤CB+d*Real.log 3+(-d*Real.log (nreal n)):=by nlinarith [mul_le_mul_of_nonneg_left hL hd]
    have h :=Real.exp_le_exp.mpr hh
    rw [Real.exp_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _))
  have hUpper:∀ᶠ n in atTop,renyi (fun i=>Complex.normSq (a n i)) q0≤d*Real.log (nreal n)+C:=by
    filter_upwards [hdepthA.eventually hSpec] with n hn
    have h:(A n:ℝ)≤n:=by exact_mod_cast hA n
    have hL:Real.log ((A n:ℝ)+1)≤Real.log (nreal n):=Real.log_le_log (by positivity) (by unfold nreal; linarith)
    exact hn.trans (add_le_add (mul_le_mul_of_nonneg_left hL hd) ((le_max_right _ _).trans (le_max_left _ _)))
  have hUpperH:∀ᶠ n in atTop,entropy (fun i=>Complex.normSq (a n i))≤d*Real.log (nreal n)+C:=by
    filter_upwards [hUpper] with n hn
    exact (entropy_le_low_renyi _ (fun _=>Complex.normSq_nonneg _) (ha n) q0 hq0 hq01).trans hn
  by_cases hl:q<1
  · have he:q0=q:=if_pos hl
    rw [he] at hUpper
    have h:=low_renyi_log_physical_ac ν hac EA EB a b' X Y T scale (gamma G) (gamma G) q d C s α β hq hl hd hC hα hβ hT (hsc.eventually (eventually_ge_atTop 0)) (gamma_pos G) (gamma_pos G) ha hb' (fun n=>wordLevel_injective E _) (fun n=>wordLevel_injective E _) hX hY hlog hgapA hgapB hcolA hcolB (fun Cf hCf=>hR Cf hCf 2 (by norm_num)) hUpper
    simp only [hl,if_pos,pureOrder,ne_of_lt hl,if_false,pureRenyi_word_grouped _ _ _ _ _ _ hq]
    exact h
  · by_cases he:q=1
    · have he0:q0=1/2:=if_neg hl
      rw [he0] at hUpper
      have h:=shannon_log_physical_ac ν hac EA EB a b' X Y T scale (gamma G) (gamma G) d C s α β (2*Fintype.card V) 0 hd hC hα hβ hT hsc (gamma_pos G) (gamma_pos G) ha hb' (fun n=>wordLevel_injective E _) (fun n=>wordLevel_injective E _) hX hY hlog hgapA hgapB hcolA hcolB hR hUpper hcard
      rw [sumLaw_standard α β hαβ] at h
      simp only [hl,if_false,he,if_pos,pureOrder,pureEntropy_word_grouped]
      simpa using h
    · have hh:1<q:=lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm he)
      have h:=high_renyi_log_physical ν EA EB a b' X Y T scale q d C s α β hh hd hC hα hβ hT hsc ha hb' hX hY hlog hUpperH
      simp only [hl,if_false,he,pureOrder,pureRenyi_word_grouped _ _ _ _ _ _ hq]
      exact h
#print axioms strongWord_pure_log
end FractalFiniteInfoEntropy
