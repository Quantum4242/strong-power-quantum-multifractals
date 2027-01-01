import FractalFiniteInfoRenyiPhysicalShannon
import FractalArithmeticClockConvergence
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalPairEntropy FractalPurity FractalOverlap FractalFiniteInfo FractalEntropyFinite
variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]

open FractalArithmetic

theorem shannon_log_physical_ac (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (X:(n:ℕ)→S n→ℝ) (Y:(n:ℕ)→R n→ℝ) (T scale cA cB:ℕ→ℝ)
    (d C z σA σB D cardC:ℝ) (hd:0≤d) (hC:0≤C)
    (hσA:0<σA) (hσB:0<σB) (hT:∀ n,0<T n) (hscale:Tendsto scale atTop atTop)
    (hcA:∀ n,0<cA n) (hcB:∀ n,0<cB n)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (hE:∀ n,Function.Injective (E n)) (hF:∀ n,Function.Injective (F n))
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss σA)))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 (scaledProb stdGauss σB)))
    (hlog:∀ n i j,T n* |E n i| * |F n j|=Real.exp (scale n*(X n i+Y n j+z)))
    (hgapA:∀ n i j,E n i≠E n j → cA n*max |E n i| |E n j|≤ |E n i-E n j|)
    (hgapB:∀ n i j,F n i≠F n j → cB n*max |F n i| |F n j|≤ |F n i-F n j|)
    (hcollA:∀ᶠ n in atTop,∑ i,Complex.normSq (a n i)^2≤C*Real.exp (-d*Real.log (nreal n)))
    (hcollB:∀ᶠ n in atTop,∑ i,Complex.normSq (b n i)^2≤C*Real.exp (-d*Real.log (nreal n)))
    (herror:∀ CFourier≥0,∀ m>0,∀ᶠ n in atTop,CFourier/(cA n*cB n*Real.exp (scale n*m))≤Real.exp (-d*Real.log (nreal n)))
    (hupper:∀ᶠ n in atTop,renyi (fun k=>Complex.normSq (a n k)) (1/2)≤d*Real.log (nreal n)+C)
    (hcard:∀ᶠ n in atTop,Real.log (Fintype.card (S n):ℝ)≤D*Real.log (nreal n)+cardC):
    let p:=((sumLaw (scaledProb stdGauss σA) (scaledProb stdGauss σB):Measure ℝ).real (Ioi (-z)))
    let H:=fun n v=>pureEntropy (E n) (F n) (a n) (b n) (T n*v)/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>d*p) ∧ Tendsto (fun n=>∫ v,H n v ∂ν) atTop (𝓝 (d*p)):=by
  dsimp only
  let p:=((sumLaw (scaledProb stdGauss σA) (scaledProb stdGauss σB):Measure ℝ).real (Ioi (-z)))
  have hp:0≤p:=ENNReal.toReal_nonneg
  have hp1:p≤1:=by
    unfold p
    rw [←ENNReal.toReal_one]
    exact ENNReal.toReal_mono (by simp) (by exact prob_le_one)
  let H:=fun n v=>pureEntropy (E n) (F n) (a n) (b n) (T n*v)/Real.log (nreal n)
  have hm:∀ n,Measurable (H n):=fun n=>(((pureEntropy_continuous _ _ _ _ (ha n) (hb n)).comp (continuous_const.mul continuous_id)).measurable).div_const _
  have hP:TendstoInMeasure ν H atTop (fun _=>d*p):=by
    apply ac_convergence_in_probability_transfer ν hac H _ hm measurable_const
    intro g hg
    letI:=densityLaw_probability g hg
    obtain ⟨Cf,hCf,_,hFourier⟩:=densityLaw_quantitative g hg
    have hF':∀ u,u≠0→‖timingChar (densityLaw g) u‖≤Cf/|u|:=by
      intro u hu
      apply (le_div_iff₀ (abs_pos.mpr hu)).2
      simpa only [mul_comm] using hFourier u
    exact (shannon_log_physical (densityLaw g) E F a b X Y T scale cA cB d C z σA σB Cf D cardC hd hC hσA hσB hT hscale hcA hcB hCf ha hb hE hF hX hY hlog hgapA hgapB hF' hcollA hcollB (herror Cf hCf) hupper hcard).1
  refine ⟨hP,bounded_probability_expectation ν H (d*p) (d+1) hm ?_ hP⟩
  filter_upwards [hupper,(logDepth_div_const C).eventually (eventually_lt_nhds zero_lt_one)] with n hn hlim
  intro v
  have hpos:0≤H n v:=by
    let q:=(reduced_hermitian (E n) (F n) (a n) (b n) (T n*v)).eigenvalues
    have hq:∀ i,0≤q i:=Matrix.eigenvalues_self_mul_conjTranspose_nonneg _
    have hs:∑ i,q i=1:=pure_eigen_sum _ _ _ _ _ (ha n) (hb n)
    exact div_nonneg (entropy_nonneg q hq (fun i=>hs ▸ single_le_sum (fun j _=>hq j) (mem_univ i))) (logDepth_pos n).le
  have hU:H n v≤d+C/Real.log (nreal n):=by
    dsimp [H]
    apply (div_le_iff₀ (logDepth_pos n)).2
    calc
      _≤entropy (fun j=>Complex.normSq (a n j)):=(actual_entropy_bounds _ _ _ _ _ (ha n) (hb n)).2
      _≤renyi (fun j=>Complex.normSq (a n j)) (1/2):=entropy_le_low_renyi _ (fun _=>Complex.normSq_nonneg _) (ha n) _ (by norm_num) (by norm_num)
      _≤_:=hn.trans_eq (by field_simp [(logDepth_pos n).ne'])
  exact abs_le.2 ⟨by nlinarith [hpos,mul_le_mul_of_nonneg_left hp1 hd],by nlinarith [hU,mul_nonneg hd hp]⟩

theorem low_renyi_log_physical_ac (ν:Measure ℝ) [IsProbabilityMeasure ν] (hac:ν ≪ volume)
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (X:(n:ℕ)→S n→ℝ) (Y:(n:ℕ)→R n→ℝ) (T scale cA cB:ℕ→ℝ)
    (α d C z σA σB:ℝ) (hα:0<α) (hlt:α<1) (hd:0≤d) (hC:0≤C)
    (hσA:0<σA) (hσB:0<σB) (hT:∀ n,0<T n) (hscale:∀ᶠ n in atTop,0≤scale n)
    (hcA:∀ n,0<cA n) (hcB:∀ n,0<cB n)
    (ha:∀ n,∑ i,Complex.normSq (a n i)=1) (hb:∀ n,∑ j,Complex.normSq (b n j)=1)
    (hE:∀ n,Function.Injective (E n)) (hF:∀ n,Function.Injective (F n))
    (hX:Tendsto (fun n=>specProb (fun i=>Complex.normSq (a n i)) (X n) (fun _=>Complex.normSq_nonneg _) (ha n)) atTop (𝓝 (scaledProb stdGauss σA)))
    (hY:Tendsto (fun n=>specProb (fun j=>Complex.normSq (b n j)) (Y n) (fun _=>Complex.normSq_nonneg _) (hb n)) atTop (𝓝 (scaledProb stdGauss σB)))
    (hlog:∀ n i j,T n* |E n i| * |F n j|=Real.exp (scale n*(X n i+Y n j+z)))
    (hgapA:∀ n i j,E n i≠E n j → cA n*max |E n i| |E n j|≤ |E n i-E n j|)
    (hgapB:∀ n i j,F n i≠F n j → cB n*max |F n i| |F n j|≤ |F n i-F n j|)
    (hcollA:∀ᶠ n in atTop,∑ i,Complex.normSq (a n i)^2≤C*Real.exp (-d*Real.log (nreal n)))
    (hcollB:∀ᶠ n in atTop,∑ i,Complex.normSq (b n i)^2≤C*Real.exp (-d*Real.log (nreal n)))
    (herror:∀ CFourier≥0,∀ᶠ n in atTop,CFourier/(cA n*cB n*Real.exp (scale n*2))≤Real.exp (-d*Real.log (nreal n)))
    (hupper:∀ᶠ n in atTop,renyi (fun k=>Complex.normSq (a n k)) α≤d*Real.log (nreal n)+C):
    let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
    TendstoInMeasure ν H atTop (fun _=>d) ∧ Tendsto (fun n=>∫ v,H n v ∂ν) atTop (𝓝 d):=by
  dsimp only
  let H:=fun n v=>pureRenyi (E n) (F n) (a n) (b n) (T n*v) α/Real.log (nreal n)
  have hα1:α≠1:=ne_of_lt hlt
  have hm:∀ n,Measurable (H n):=fun n=>(((pureRenyi_continuous _ _ _ _ α hα (ha n) (hb n)).comp (continuous_const.mul continuous_id)).measurable).div_const _
  have hP:TendstoInMeasure ν H atTop (fun _=>d):=by
    apply ac_convergence_in_probability_transfer ν hac H _ hm measurable_const
    intro g hg
    letI:=densityLaw_probability g hg
    obtain ⟨Cf,hCf,_,hFourier⟩:=densityLaw_quantitative g hg
    have hF':∀ u,u≠0→‖timingChar (densityLaw g) u‖≤Cf/|u|:=by
      intro u hu
      apply (le_div_iff₀ (abs_pos.mpr hu)).2
      simpa only [mul_comm] using hFourier u
    exact (low_renyi_log_physical (densityLaw g) E F a b X Y T scale cA cB α d C z σA σB Cf hα hlt hd hC hσA hσB hT hscale hcA hcB hCf ha hb hE hF hX hY hlog hgapA hgapB hF' hcollA hcollB (herror Cf hCf) hupper).1
  refine ⟨hP,bounded_probability_expectation ν H d (d+1) hm ?_ hP⟩
  filter_upwards [hupper,(logDepth_div_const C).eventually (eventually_lt_nhds zero_lt_one)] with n hn hlim
  intro v
  have hpos:0≤H n v:=div_nonneg (pureRenyi_nonneg _ _ _ _ _ α (ha n) (hb n) hα hα1) (logDepth_pos n).le
  have hU:H n v≤d+C/Real.log (nreal n):=by
    dsimp [H]
    apply (div_le_iff₀ (logDepth_pos n)).2
    exact (pureRenyi_upper _ _ _ _ _ α (ha n) (hb n) hα hα1).trans (hn.trans_eq (by field_simp [(logDepth_pos n).ne']))
  exact abs_le.2 ⟨by linarith,by linarith⟩
#print axioms shannon_log_physical_ac
#print axioms low_renyi_log_physical_ac
end FractalFiniteInfoEntropy
