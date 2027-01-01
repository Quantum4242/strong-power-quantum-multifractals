import FractalFiniteInfoEntropyDepthScale

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalArithmetic FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalEnergyEntropy FractalSignedLattice FractalFourierCube FractalLatticeMoment FractalIIDMoments
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] {r:ℕ}

lemma wordLevel_injective (E:V→ℝ) (n:ℕ) :
    Function.Injective (wordLevelEnergy E n):=Subtype.val_injective

lemma wordLevel_gap (E:V→ℝ) (G:ℝ) (hG:0≤G)
    (hgap:∀ n (u v:Fin n→V),energy E u≠energy E v →
      gamma G n*max |energy E u| |energy E v|≤|energy E u-energy E v|)
    (k n:ℕ) (hk:k≤n) (i j:wordLevels E k) (hij:i≠j) :
    gamma G n*max |wordLevelEnergy E k i| |wordLevelEnergy E k j|≤
      |wordLevelEnergy E k i-wordLevelEnergy E k j| := by
  obtain ⟨u,_,hu⟩:=Finset.mem_image.mp i.property
  obtain ⟨v,_,hv⟩:=Finset.mem_image.mp j.property
  have hne:energy E u≠energy E v:=by intro he; apply hij; exact Subtype.ext (hu.symm.trans (he.trans hv))
  unfold wordLevelEnergy
  rw [←hu,←hv]
  exact (mul_le_mul_of_nonneg_right (gamma_mono_depth G hG k n hk)
    (le_trans (abs_nonneg _) (le_max_left _ _))).trans (hgap k u v hne)

def wordCritClock (m s:ℝ) (scale:ℕ→ℝ) (n:ℕ) : ℝ:=Real.exp ((n:ℝ)*m+s*scale n)

def wordCritLog (E:V→ℝ) (m:ℝ) (scale:ℕ→ℝ) (depth:ℕ→ℕ) (n:ℕ)
    (i:wordLevels E (depth n)) : ℝ :=
  (Real.log |wordLevelEnergy E (depth n) i|+(depth n:ℝ)*m)/scale n

lemma wordCritLog_product (E:V→ℝ) (hE:∀ i,E i≠0) (m s:ℝ) (scale:ℕ→ℝ)
    (hscale:∀ n,0<scale n) (A B:ℕ→ℕ) (hab:∀ n,A n+B n=n) (n:ℕ)
    (i:wordLevels E (A n)) (j:wordLevels E (B n)) :
    wordCritClock m s scale n* |wordLevelEnergy E (A n) i| * |wordLevelEnergy E (B n) j|=
      Real.exp (scale n*(wordCritLog E m scale A n i+wordCritLog E m scale B n j+s)) := by
  unfold wordCritClock wordCritLog
  have hh : (A n:ℝ)+(B n:ℝ)=n:=by exact_mod_cast hab n
  have he : scale n*((Real.log |wordLevelEnergy E (A n) i|+↑(A n)*m)/scale n+
      (Real.log |wordLevelEnergy E (B n) j|+↑(B n)*m)/scale n+s)=
      ((n:ℝ)*m+s*scale n)+Real.log |wordLevelEnergy E (A n) i|+Real.log |wordLevelEnergy E (B n) j| := by
    field_simp [(hscale n).ne']
    nlinarith [congrArg (fun t:ℝ=>t*m) hh]
  rw [he]
  conv_rhs => rw [Real.exp_add,Real.exp_add,Real.exp_log (abs_pos.mpr (wordLevel_nonzero E _ hE _)),
    Real.exp_log (abs_pos.mpr (wordLevel_nonzero E _ hE _))]

lemma wordCritLog_single (E:V→ℝ) (hE:∀ i,E i≠0) (m s:ℝ) (scale:ℕ→ℝ)
    (hscale:∀ n,0<scale n) (n:ℕ) (i:wordLevels E n) :
    wordCritClock m s scale n* |wordLevelEnergy E n i|=
      Real.exp (scale n*(wordCritLog E m scale id n i+s)) := by
  unfold wordCritClock wordCritLog
  have he : scale n*((Real.log |wordLevelEnergy E n i|+(n:ℝ)*m)/scale n+s)=
      ((n:ℝ)*m+s*scale n)+Real.log |wordLevelEnergy E n i| := by
    field_simp [(hscale n).ne']
    <;> ring
  simp only [id_eq]
  rw [he]
  conv_rhs => rw [Real.exp_add,Real.exp_log (abs_pos.mpr (wordLevel_nonzero E _ hE _))]

/-- End-to-end critical mixed QMI on the actual strong product spectral
word evolution for a quantitative timing law. The three entropy
limits use the same verified normal fast probability. Only the
explicit multiplicative-label rank, polynomial relative gap and cut
normalization hypotheses remain. -/
theorem strongWord_criticalQMI
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:V→ℝ) (b:V→ℂ)
    (m σ s C G:ℝ) (scale:ℕ→ℝ) (A B:ℕ→ℕ) (η θ α β:ℝ)
    (hE:∀ i,E i≠0) (hσ:0<σ) (hs:∀ n,0<scale n) (hC:0≤C) (hG:0≤G)
    (hα:0<α) (hβ:0<β) (hαβ:α^2+β^2=1) (hη:0<η) (hθ:0<θ)
    (hb:∑ i,Complex.normSq (b i)=1)
    (h0:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/σ)=0)
    (h1:∑ i,Complex.normSq (b i)*((logMagnitude (E i)-m)/σ)^2=1)
    (hdepthA:Tendsto A atTop atTop) (hdepthB:Tendsto B atTop atTop)
    (hAB:∀ n,A n+B n=n)
    (hηlim:Tendsto (fun n=>(A n:ℝ)/n) atTop (𝓝 η))
    (hθlim:Tendsto (fun n=>(B n:ℝ)/n) atTop (𝓝 θ))
    (hcutA:Tendsto (fun n=>σ*Real.sqrt (A n:ℝ)/scale n) atTop (𝓝 α))
    (hcutB:Tendsto (fun n=>σ*Real.sqrt (B n:ℝ)/scale n) atTop (𝓝 β))
    (hcut:Tendsto (fun n:ℕ=>σ*Real.sqrt (n:ℝ)/scale n) atTop (𝓝 1))
    (hscale:∀ q:ℝ,0<q → ∀ᶠ n:ℕ in atTop,Real.sqrt (Real.sqrt n)≤scale n*q)
    (hgap:∀ n (u v:Fin n→V),energy E u≠energy E v →
      gamma G n*max |energy E u| |energy E v|≤|energy E u-energy E v|)
    (hsmall:∀ u,‖timingChar ν u-1‖≤C* |u|)
    (hlarge:∀ u,u≠0 → ‖timingChar ν u‖≤C/|u|)
    (v:V→Label r) (hv:Full (law b) v) (decode:Multiplicative (Label r)→*ℝ)
    (hdecode:Function.Injective decode) (c0:ℝ) (hc0:c0≠0)
    (hlabel:∀ i,law b i≠0 → E i=c0*decode (Multiplicative.ofAdd (v i))) :
    Tendsto (fun n:ℕ=>observedQMI ν (energy (K:=Fin (A n)) E) (energy (K:=Fin (B n)) E)
      (wordAmp b) (wordAmp b) (wordCritClock m s scale n)/Real.log n) atTop
      (𝓝 ((r:ℝ)/2*((stdGauss:Measure ℝ).real (Ioi (-s))))) := by
  letI : ∀ n,Nonempty (wordLevels E (A n)) := fun n=>⟨label (energy E) (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  letI : ∀ n,Nonempty (wordLevels E (B n)) := fun n=>⟨label (energy E) (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  letI : ∀ n,Nonempty (wordLevels E n) := fun n=>⟨label (energy E) (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  let T:=wordCritClock m s scale
  let X:=wordCritLog E m scale A
  let Y:=wordCritLog E m scale B
  let Z:=wordCritLog E m scale id
  let d:ℝ:=r/2
  let D:ℝ:=2*Fintype.card V
  have hA:∀ n,A n≤n:=fun n=>by have:=hAB n; omega
  have hB:∀ n,B n≤n:=fun n=>by have:=hAB n; omega
  have hid:Tendsto (fun n:ℕ=>(n:ℝ)/n) atTop (𝓝 1):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by exact_mod_cast hn.ne')).symm
  obtain ⟨CA,hCA,hscaleA⟩:=wordLevel_depth_scale E b hb v hv decode hdecode c0 hc0 hlabel A η hη hdepthA hηlim
  obtain ⟨CB,hCB,hscaleB⟩:=wordLevel_depth_scale E b hb v hv decode hdecode c0 hc0 hlabel B θ hθ hdepthB hθlim
  obtain ⟨CJ,hCJ,hscaleJ⟩:=wordLevel_scale E b hb v hv decode hdecode c0 hc0 hlabel
  have hX:=groupedWordLog_CLT E b m σ scale A α hE hσ hs hb h0 h1 hdepthA hcutA
  have hY:=groupedWordLog_CLT E b m σ scale B β hE hσ hs hb h0 h1 hdepthB hcutB
  have hZ:=groupedWordLog_CLT E b m σ scale id 1 hE hσ hs hb h0 h1 tendsto_id hcut
  have hT:∀ n,0<T n:=fun _=>Real.exp_pos _
  have hspos:∀ᶠ n in atTop,0<scale n:=Eventually.of_forall hs
  have hd:0≤d:=by positivity
  have hD:0≤D:=by positivity
  have hleft:=critical_left_entropy_limit ν (fun n=>wordLevelEnergy E (A n)) (fun n=>wordLevelEnergy E (B n))
    (fun n=>wordLevelAmp E b (A n)) (fun n=>wordLevelAmp E b (B n)) X Y T scale (gamma G)
    α β s C d CA D hα hβ hC hd hCA hD (fun n=>wordLevelAmp_norm E b (A n) hb)
    (fun n=>wordLevelAmp_norm E b (B n) hb) hT hspos (gamma_pos G) (fun n=>wordLevel_injective E (A n))
    (hscaleA.mono fun _ h=>h.1) (hscaleA.mono fun _ h=>h.2) (wordLevel_logcard E A hA)
    (Eventually.of_forall (fun n=>wordCritLog_product E hE m s scale hs A B hAB n))
    (fun n=>wordLevel_gap E G hG hgap (A n) n (hA n)) hsmall hlarge
    (fun q hq=>wordLevel_kernel_error E A hA C G q hC scale (hscale q hq)) hX hY
  rw [sumLaw_standard α β hαβ] at hleft
  have hleftRaw := hleft.congr (fun n:ℕ=>(congrArg (fun x:ℝ=>x/Real.log n)
    (wordLeft_entropy ν E b (A n) (B n) (T n) hb)).symm)
  have hBA:∀ n,B n+A n=n:=fun n=>by rw [add_comm,hAB]
  have hright:=critical_left_entropy_limit ν (fun n=>wordLevelEnergy E (B n)) (fun n=>wordLevelEnergy E (A n))
    (fun n=>wordLevelAmp E b (B n)) (fun n=>wordLevelAmp E b (A n)) Y X T scale (gamma G)
    β α s C d CB D hβ hα hC hd hCB hD (fun n=>wordLevelAmp_norm E b (B n) hb)
    (fun n=>wordLevelAmp_norm E b (A n) hb) hT hspos (gamma_pos G) (fun n=>wordLevel_injective E (B n))
    (hscaleB.mono fun _ h=>h.1) (hscaleB.mono fun _ h=>h.2) (wordLevel_logcard E B hB)
    (Eventually.of_forall (fun n=>wordCritLog_product E hE m s scale hs B A hBA n))
    (fun n=>wordLevel_gap E G hG hgap (B n) n (hB n)) hsmall hlarge
    (fun q hq=>wordLevel_kernel_error E B hB C G q hC scale (hscale q hq)) hY hX
  rw [sumLaw_standard β α (by linarith)] at hright
  have hrightRaw := hright.congr (fun n:ℕ=>(congrArg (fun x:ℝ=>x/Real.log n)
    ((right_entropy_swap ν (energy (K:=Fin (A n)) E) (energy (K:=Fin (B n)) E) (wordAmp b) (wordAmp b) (T n)).trans
      (wordLeft_entropy ν E b (B n) (A n) (T n) hb))).symm)
  have hjoint:=critical_joint_entropy_limit ν (wordLevelEnergy E) (wordLevelAmp E b) Z T scale (gamma G)
    1 s C d CJ D one_pos hC hd hCJ hD (fun n=>wordLevelAmp_norm E b n hb)
    hT hspos (gamma_pos G) (wordLevel_injective E) (hscaleJ.mono fun _ h=>h.1)
    (hscaleJ.mono fun _ h=>h.2) (wordLevel_logcard E id (fun _=>le_rfl))
    (Eventually.of_forall (wordCritLog_single E hE m s scale hs))
    (fun n=>wordLevel_gap E G hG hgap n n le_rfl) hsmall hlarge
    (fun q hq=>wordLevel_kernel_error E id (fun _=>le_rfl) C G q hC scale (hscale q hq)) hZ
  rw [show scaledProb stdGauss 1=stdGauss by apply Subtype.ext; change (scaledProb stdGauss 1:Measure ℝ)=(stdGauss:Measure ℝ); rw [scaledGauss_measure]; simp [stdGauss]; congr 1] at hjoint
  have hjointRaw:=hjoint.congr (fun n:ℕ=>by
    have hh:=wordJoint_entropy ν E b (A n) (B n) (T n)
    let F:= fun k:ℕ=>spectralEntropy (timedDensity ν (wordLevelEnergy E k) (wordLevelAmp E b k) (T n))
      (timedDensity_psd ν (wordLevelEnergy E k) (wordLevelAmp E b k) (T n)).isHermitian
    have hh' := congrArg F (hAB n)
    exact (congrArg (fun x:ℝ=>x/Real.log n) (hh.trans hh')).symm)
  have h:=observedQMI_log_limit ν (fun n=>energy (K:=Fin (A n)) E) (fun n=>energy (K:=Fin (B n)) E)
    (fun _=>wordAmp b) (fun _=>wordAmp b) T _ _ _ hleftRaw hrightRaw hjointRaw
  simpa [d] using h

#print axioms wordLevel_gap
#print axioms strongWord_criticalQMI
end FractalFiniteInfoEntropy
