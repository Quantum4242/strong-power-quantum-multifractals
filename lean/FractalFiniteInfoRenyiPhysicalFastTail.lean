import FractalFiniteInfoRenyiPhysicalLow
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal
namespace FractalFiniteInfoEntropy
open FractalPairEntropy FractalPurity FractalOverlap FractalFiniteInfo
variable {S R:ℕ→Type*} [∀ n,Fintype (S n)] [∀ n,DecidableEq (S n)] [∀ n,Nonempty (S n)]
    [∀ n,Fintype (R n)] [∀ n,DecidableEq (R n)] [∀ n,Nonempty (R n)]
    {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem fast_purity_tail_physical (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→S n→ℝ) (F:(n:ℕ)→R n→ℝ)
    (a:(n:ℕ)→S n→ℂ) (b:(n:ℕ)→R n→ℂ)
    (X:(n:ℕ)→S n→ℝ) (Y:(n:ℕ)→R n→ℝ) (T scale cA cB:ℕ→ℝ)
    (f:(n:ℕ)→S n→I) (g:(n:ℕ)→R n→J) (i:I) (j:J)
    (d C z m mA mB CFourier:ℝ) (hC:0≤C) (hmA:0<mA) (hmB:0<mB)
    (hT:∀ n,0<T n) (hscale:∀ᶠ n in atTop,0≤scale n)
    (hcA:∀ n,0<cA n) (hcB:∀ n,0<cB n) (hCF:0≤CFourier)
    (hf:∀ᶠ n in atTop,∀ i,mA≤partMass (a n) (f n) i)
    (hg:∀ᶠ n in atTop,∀ j,mB≤partMass (b n) (g n) j)
    (hE:∀ n,Function.Injective (E n)) (hF:∀ n,Function.Injective (F n))
    (hlog:∀ n i j,T n* |E n i| * |F n j|=Real.exp (scale n*(X n i+Y n j+z)))
    (hgapA:∀ n i j,E n i≠E n j → cA n*max |E n i| |E n j|≤ |E n i-E n j|)
    (hgapB:∀ n i j,F n i≠F n j → cB n*max |F n i| |F n j|≤ |F n i-F n j|)
    (hFourier:∀ u,u≠0 → ‖timingChar ν u‖≤CFourier/ |u|)
    (hcollA:∀ᶠ n in atTop,∑ i,Complex.normSq (a n i)^2≤C*Real.exp (-d*Real.log (nreal n)))
    (hcollB:∀ᶠ n in atTop,∑ i,Complex.normSq (b n i)^2≤C*Real.exp (-d*Real.log (nreal n)))
    (herror:∀ᶠ n in atTop,CFourier/(cA n*cB n*Real.exp (scale n*m))≤Real.exp (-d*Real.log (nreal n)))
    (hphysical:∀ᶠ n in atTop,∀ x y,f n x=i → g n y=j → m≤X n x+Y n y+z):
    ∀ ε>0,Tendsto (fun n=>ν.real {v|Real.exp (-(d-ε)*Real.log (nreal n))≤
        (purity (E n) (F n) (partAmp (a n) (f n) i) (partAmp (b n) (g n) j) (T n*v)).re}) atTop (𝓝 0):=by
  let P:=fun n v=>(purity (E n) (F n) (partAmp (a n) (f n) i) (partAmp (b n) (g n) j) (T n*v)).re
  let C0:=C/mA^2+C/mB^2+1
  have hC0:0≤C0:=by dsimp [C0]; positivity
  have hmean:∀ᶠ n in atTop,∫ v,P n v ∂ν≤C0*Real.exp (-d*Real.log (nreal n)):=by
    filter_upwards [hf,hg,hscale,hcollA,hcollB,herror,hphysical] with n hnf hng hsc hc1 hc2 herr hfast
    have hfp:∀ i,0<partMass (a n) (f n) i:=fun i=>hmA.trans_le (hnf i)
    have hgp:∀ j,0<partMass (b n) (g n) j:=fun j=>hmB.trans_le (hng j)
    have hh:=fast_rectangle_mean_purity ν (E n) (F n) (X n) (Y n) (a n) (b n)
      (f n) (g n) i j (hfp i) (hgp j) (T n) (scale n) z (cA n) (cB n) CFourier m
      (hT n) hsc (hcA n) (hcB n) hCF (hE n) (hF n) (hlog n) (hgapA n) (hgapB n) hfast hFourier
    have h1:(∑ x,Complex.normSq (a n x)^2)/(partMass (a n) (f n) i)^2 ≤ C/mA^2*Real.exp (-d*Real.log (nreal n)):=by
      calc
        _≤(C*Real.exp (-d*Real.log (nreal n)))/(partMass (a n) (f n) i)^2:=div_le_div_of_nonneg_right hc1 (by positivity)
        _≤_:=by
          rw [mul_comm C, mul_div_assoc, mul_comm]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hmA.le (hnf i) _)) (Real.exp_nonneg _)
    have h2:(∑ x,Complex.normSq (b n x)^2)/(partMass (b n) (g n) j)^2 ≤ C/mB^2*Real.exp (-d*Real.log (nreal n)):=by
      calc
        _≤(C*Real.exp (-d*Real.log (nreal n)))/(partMass (b n) (g n) j)^2:=div_le_div_of_nonneg_right hc2 (by positivity)
        _≤_:=by
          rw [mul_comm C,mul_div_assoc,mul_comm]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hmB.le (hng j) _)) (Real.exp_nonneg _)
    unfold P
    rw [←observedPurity_re]
    unfold C0
    linarith [hh,h1,h2,herr]
  have hfast:∀ ε>0,Tendsto (fun n=>ν.real {v|Real.exp (-(d-ε)*Real.log (nreal n))≤P n v}) atTop (𝓝 0):=by
    intro ε hε
    apply bad_purity_prob ν P d C0 ε hε hC0
    · intro n
      exact (purity_integrable ν _ _ _ _ _).re
    · exact fun n v=>purity_re_nonneg _ _ _ _ _
    · exact hmean
  exact hfast
#print axioms fast_purity_tail_physical
end FractalFiniteInfoEntropy
