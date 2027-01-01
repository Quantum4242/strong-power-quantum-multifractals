import FractalFiniteInfoRenyiShannonBounds
import FractalFiniteInfoEntropyError
import Mathlib.Topology.UniformSpace.HeineCantor
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter Set
open scoped ComplexOrder Matrix ComplexConjugate BigOperators Topology
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy FractalPurity FractalCesaro
variable {S R:Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R] [DecidableEq R] [Nonempty R]

lemma reduced_cont (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ):
    Continuous (fun t=>reduced E F a b t):=by
  have hB:Continuous (fun t=>coeffMat E F a b t):=continuous_matrix fun i j=>continuous_const.mul (continuous_phase _)
  exact hB.matrix_mul hB.matrix_conjTranspose

lemma reduced_trace_one (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1):
    (reduced E F a b t).trace=1:=by
  unfold Matrix.trace Matrix.diag
  simp_rw [reduced_diagonal E F a b t hb]
  rw [←Complex.ofReal_sum,ha,Complex.ofReal_one]

lemma pureEntropy_continuous (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1):
    Continuous (fun t=>pureEntropy E F a b t):=by
  apply continuous_iff_continuousAt.2
  intro t
  let D : ℝ := Fintype.card S
  let err:=fun s=>∑ i,∑ j,‖reduced E F a b s i j-reduced E F a b t i j‖
  have herr:Continuous err:=by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((reduced_cont E F a b).matrix_elem i j).sub continuous_const).norm
  have h0:err t=0:=by simp [err]
  have hlim:Tendsto err (𝓝 t) (𝓝 0):=h0 ▸ herr.continuousAt.tendsto
  have hlim':Tendsto (fun s=>2*Real.sqrt (D^3*err s)+D^3*err s*(Real.log D+1)) (𝓝 t) (𝓝 0):=by
    have hc:Continuous (fun ε:ℝ=>2*Real.sqrt (D^3*ε)+D^3*ε*(Real.log D+1)):=by fun_prop
    simpa only [Function.comp_def,mul_zero,Real.sqrt_zero,zero_mul,add_zero] using (hc.continuousAt (x:=0)).tendsto.comp hlim
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hlim'
  exact Eventually.of_forall fun s=>by
    have he (i j:S): ‖reduced E F a b s i j-reduced E F a b t i j‖≤err s:=by
      unfold err
      calc
        _ ≤ ∑ k,‖reduced E F a b s i k-reduced E F a b t i k‖:=single_le_sum (fun k _=>norm_nonneg _) (mem_univ j)
        _ ≤ _:=single_le_sum (fun k _=>sum_nonneg fun l _=>norm_nonneg _) (mem_univ i)
    have hnon:0≤err s:=sum_nonneg fun i _=>sum_nonneg fun j _=>norm_nonneg _
    have hh:=spectral_entropy_error (reduced E F a b s) (reduced E F a b t)
      (Matrix.posSemidef_self_mul_conjTranspose (coeffMat E F a b s))
      (Matrix.posSemidef_self_mul_conjTranspose (coeffMat E F a b t))
      (reduced_trace_one E F a b s ha hb) (reduced_trace_one E F a b t ha hb) (err s) hnon he
    rw [Real.norm_eq_abs]
    unfold pureEntropy
    exact hh

/-- Scalar uniform continuity on [0,1] and diagonal Jensen control the
spectral alpha moment without choosing a continuous eigenvector basis. -/
theorem spectral_moment_entry_continuity (α ε:ℝ) (hα:0<α) (hε:0<ε):
    ∃ δ>0,∀ (A B:Matrix S S ℂ) (ha:A.PosSemidef) (hb:B.PosSemidef),
      A.trace=1 → B.trace=1 → (∀ i j,‖A i j-B i j‖≤δ) →
      |moment ha.isHermitian.eigenvalues α-moment hb.isHermitian.eigenvalues α|<ε := by
  let D : ℝ := Fintype.card S
  have hD:0<D:=by dsimp [D]; exact_mod_cast Fintype.card_pos
  have hc:UniformContinuousOn (fun x:ℝ=>x^α) (Icc 0 1):=
    isCompact_Icc.uniformContinuousOn_of_continuous (Real.continuous_rpow_const hα.le).continuousOn
  obtain ⟨δ,hδ,hnear⟩:=Metric.uniformContinuousOn_iff.mp hc (ε/(2*D)) (by positivity)
  refine ⟨δ/(2*D^2),by positivity,?_⟩
  intro A B ha hb hta htb hAB
  have hdiag (U:unitary (Matrix S S ℂ)) (i:S):
      |((conjugate U A i i).re)^α-((conjugate U B i i).re)^α|<ε/(2*D):=by
    have ha':=(diagonal_probability _ (conjugate_psd U A ha) ((conjugate_trace U A).trans hta))
    have hb':=(diagonal_probability _ (conjugate_psd U B hb) ((conjugate_trace U B).trans htb))
    have herror:=conjugate_entry_error (A-B) U (δ/(2*D^2)) (by positivity) hAB i i
    have hsub:conjugate U (A-B)=conjugate U A-conjugate U B:=
      map_sub (Unitary.conjStarAlgAut ℂ _ (star U)) A B
    rw [hsub] at herror
    change ‖conjugate U A i i-conjugate U B i i‖≤_ at herror
    have herr:|((conjugate U A) i i).re-((conjugate U B) i i).re|<δ:=by
      rw [←Complex.sub_re]
      apply (Complex.abs_re_le_norm _).trans_lt (herror.trans_lt _)
      change D^2*(δ/(2*D^2))<δ
      have he:D^2*(δ/(2*D^2))=δ/2:=by field_simp
      rw [he]; linarith
    simpa only [Real.dist_eq] using hnear ((conjugate U A i i).re) ⟨ha'.1 i,ha'.2.2 i⟩ ((conjugate U B i i).re) ⟨hb'.1 i,hb'.2.2 i⟩ (by simpa only [Real.dist_eq] using herr)
  have hsum (U:unitary (Matrix S S ℂ)):
      |moment (fun i=>(conjugate U A i i).re) α-moment (fun i=>(conjugate U B i i).re) α|≤ε/2:=by
    unfold moment
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑ i:S,ε/(2*D):=sum_le_sum fun i _=>(hdiag U i).le
      _=ε/2:=by simp [D]; field_simp
  rcases le_total α 1 with hlo|hhi
  · have hAB':moment ha.isHermitian.eigenvalues α-moment hb.isHermitian.eigenvalues α≤ε/2:=by
      let U:=hb.isHermitian.eigenvectorUnitary
      have hA:=diagonal_moment_low (conjugate U A) (conjugate_psd U A ha).isHermitian (conjugate_psd U A ha).eigenvalues_nonneg α hα.le hlo
      rw [conjugate_moment U A ha] at hA
      have hs:=hsum U
      dsimp [U] at hs
      simp_rw [conjugate_diagonal B hb.isHermitian] at hs
      linarith [le_abs_self (moment (fun i=>(conjugate U A i i).re) α-moment hb.isHermitian.eigenvalues α)]
    have hBA':moment hb.isHermitian.eigenvalues α-moment ha.isHermitian.eigenvalues α≤ε/2:=by
      let U:=ha.isHermitian.eigenvectorUnitary
      have hB:=diagonal_moment_low (conjugate U B) (conjugate_psd U B hb).isHermitian (conjugate_psd U B hb).eigenvalues_nonneg α hα.le hlo
      rw [conjugate_moment U B hb] at hB
      have hs:=hsum U
      dsimp [U] at hs
      simp_rw [conjugate_diagonal A ha.isHermitian] at hs
      linarith [neg_abs_le (moment ha.isHermitian.eigenvalues α-moment (fun i=>(conjugate U B i i).re) α)]
    exact abs_lt.2 ⟨by linarith,by linarith⟩
  · have hAB':moment ha.isHermitian.eigenvalues α-moment hb.isHermitian.eigenvalues α≤ε/2:=by
      let U:=ha.isHermitian.eigenvectorUnitary
      have hB:=diagonal_moment_high (conjugate U B) (conjugate_psd U B hb).isHermitian (conjugate_psd U B hb).eigenvalues_nonneg α hhi
      rw [conjugate_moment U B hb] at hB
      have hs:=hsum U
      dsimp [U] at hs
      simp_rw [conjugate_diagonal A ha.isHermitian] at hs
      linarith [le_abs_self (moment ha.isHermitian.eigenvalues α-moment (fun i=>(conjugate U B i i).re) α)]
    have hBA':moment hb.isHermitian.eigenvalues α-moment ha.isHermitian.eigenvalues α≤ε/2:=by
      let U:=hb.isHermitian.eigenvectorUnitary
      have hA:=diagonal_moment_high (conjugate U A) (conjugate_psd U A ha).isHermitian (conjugate_psd U A ha).eigenvalues_nonneg α hhi
      rw [conjugate_moment U A ha] at hA
      have hs:=hsum U
      dsimp [U] at hs
      simp_rw [conjugate_diagonal B hb.isHermitian] at hs
      linarith [neg_abs_le (moment (fun i=>(conjugate U A i i).re) α-moment hb.isHermitian.eigenvalues α)]
    exact abs_lt.2 ⟨by linarith,by linarith⟩

theorem pureRenyi_continuous (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (α:ℝ) (hα:0<α)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1):
    Continuous (fun t=>pureRenyi E F a b t α):=by
  have hM:Continuous (fun t=>pureMoment E F a b t α):=by
    apply continuous_iff_continuousAt.2
    intro t
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hδA⟩:=spectral_moment_entry_continuity (S:=S) α ε hα hε
    have hentries:∀ᶠ s in 𝓝 t,∀ i j,‖reduced E F a b s i j-reduced E F a b t i j‖≤δ:=by
      apply eventually_all.2
      intro i
      apply eventually_all.2
      intro j
      have ht : Tendsto (fun s=>reduced E F a b s i j) (𝓝 t) (𝓝 (reduced E F a b t i j)):=((reduced_cont E F a b).matrix_elem i j).continuousAt.tendsto
      have h:=Metric.tendsto_nhds.1 ht δ hδ
      exact h.mono fun s hs=>by simpa only [dist_eq_norm] using hs.le
    filter_upwards [hentries] with s hs
    rw [Real.dist_eq]
    exact hδA _ _ (Matrix.posSemidef_self_mul_conjTranspose _) (Matrix.posSemidef_self_mul_conjTranspose _)
      (reduced_trace_one E F a b s ha hb) (reduced_trace_one E F a b t ha hb) hs
  exact (hM.log (fun t=>(pureMoment_pos E F a b t α ha hb).ne')).div_const _
#print axioms pureEntropy_continuous
#print axioms spectral_moment_entry_continuity
#print axioms pureRenyi_continuous
end FractalFiniteInfoEntropy
