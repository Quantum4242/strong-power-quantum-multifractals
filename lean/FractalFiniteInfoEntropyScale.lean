import FractalFiniteInfoEntropyTruncation

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators ComplexOrder Topology
namespace FractalFiniteInfoEntropy
open FractalCesaro FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

lemma partAmp_restrictedLaw {R:Type*} [DecidableEq R] (a:S→ℂ) (f:S→R) (r:R)
    (hr:0<partMass a f r) :
    (fun i=>Complex.normSq (partAmp a f r i)) =
      restrictedLaw (fun i=>Complex.normSq (a i)) (fun i=>f i=r) := by
  funext i
  unfold partAmp restrictedLaw
  have he : restrictedMass (fun i=>Complex.normSq (a i)) (fun i=>f i=r)=partMass a f r := rfl
  rw [he]
  by_cases hi:f i=r <;> simp [hi,Complex.normSq_div,Complex.normSq_ofReal,Real.mul_self_sqrt hr.le]

theorem timedEntropy_scale (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ)
    (a:S→ℂ) (T ε L C:ℝ) (f:S→Fin 3) (ha:∑ i,Complex.normSq (a i)=1)
    (hr:∀ r,0<partMass a f r) (hε:0≤ε) (hC:0≤C) (hE:Function.Injective E)
    (hcol:∑ i,Complex.normSq (a i)^2≤Real.exp (C-L))
    (hH:entropy (fun i=>Complex.normSq (a i))≤L+C)
    (hslow:∀ i j,f i=0→f j=0→‖timingChar ν (T*(E i-E j))-1‖≤ε)
    (hfast:∀ i j,f i=1→f j=1→i≠j→‖timingChar ν (T*(E i-E j))‖≤ε) :
    |spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian
        -partMass a f 1*L| ≤
      Real.log 3+partMass a f 2*Real.log (Fintype.card S:ℝ)+
      entropyError (Fintype.card S) ε+2*C+2 := by
  let p:=fun i=>Complex.normSq (a i)
  have hm : restrictedMass p (fun i=>f i=1)=partMass a f 1:=rfl
  have hm' : 0<restrictedMass p (fun i=>¬f i=1) := by
    apply (hr 0).trans_le
    unfold partMass restrictedMass
    apply Finset.sum_le_sum
    intro i _
    by_cases hi:f i=0
    · simp [hi,p]
    · simp only [hi,ite_false]
      split <;> simp [p,Complex.normSq_nonneg]
  have ht:=restrictedEntropy_scale p (fun i=>f i=1) (fun _=>Complex.normSq_nonneg _) ha L C hC hcol hH
    (by rw [hm]; exact hr 1) hm'
  rw [hm,←partAmp_restrictedLaw a f 1 (hr 1)] at ht
  have h3:=timedEntropy_three_sector ν E a T ε f ha hr hε hE hslow hfast
  dsimp only at h3
  have he : spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian
      -partMass a f 1*L =
      (spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian
      -partMass a f 1*entropy (fun i=>Complex.normSq (partAmp a f 1 i)))+
      (partMass a f 1*entropy (fun i=>Complex.normSq (partAmp a f 1 i))-partMass a f 1*L) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

/-- Scaled mixed entropy endpoint from finite physical characteristic
kernel conditions, shell mass decay, and collision exponent. The
spectral index type can vary with depth; its size only enters the
proved explicit error bound. -/
theorem timedEntropy_log_limit {I:ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
    [∀ n,Nonempty (I n)]
    (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:(n:ℕ)→I n→ℝ) (a:(n:ℕ)→I n→ℂ) (T ε:ℕ→ℝ) (f:(n:ℕ)→I n→Fin 3)
    (d C p:ℝ) (hC:0≤C) (ha:∀ n,∑ i,Complex.normSq (a n i)=1)
    (hr:∀ᶠ n in atTop,∀ r,0<partMass (a n) (f n) r)
    (hε:∀ n,0≤ε n) (hE:∀ n,Function.Injective (E n))
    (hcol:∀ᶠ n in atTop,∑ i,Complex.normSq (a n i)^2≤Real.exp (C-d*Real.log n))
    (hH:∀ᶠ n in atTop,entropy (fun i=>Complex.normSq (a n i))≤d*Real.log n+C)
    (hslow:∀ᶠ n in atTop,∀ i j,f n i=0→f n j=0→
      ‖timingChar ν (T n*(E n i-E n j))-1‖≤ε n)
    (hfast:∀ᶠ n in atTop,∀ i j,f n i=1→f n j=1→i≠j→
      ‖timingChar ν (T n*(E n i-E n j))‖≤ε n)
    (hp:Tendsto (fun n=>partMass (a n) (f n) 1) atTop (𝓝 p))
    (herror:Tendsto (fun n=>(Real.log 3 +partMass (a n) (f n) 2*Real.log (Fintype.card (I n):ℝ)+
      entropyError (Fintype.card (I n)) (ε n)+2*C+2)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n=>spectralEntropy (timedDensity ν (E n) (a n) (T n))
      (timedDensity_psd ν (E n) (a n) (T n)).isHermitian /Real.log n) atTop (𝓝 (d*p)) := by
  have he : ∀ᶠ n in atTop,
      |spectralEntropy (timedDensity ν (E n) (a n) (T n))
        (timedDensity_psd ν (E n) (a n) (T n)).isHermitian /Real.log n
          -d*partMass (a n) (f n) 1|≤
      (Real.log 3 +partMass (a n) (f n) 2*Real.log (Fintype.card (I n):ℝ)+
      entropyError (Fintype.card (I n)) (ε n)+2*C+2)/Real.log n := by
    filter_upwards [hr,hcol,hH,hslow,hfast,eventually_gt_atTop 1] with n hnr hnc hnH hns hnf hn
    have hlog : 0<Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast hn)
    have hh:=timedEntropy_scale ν (E n) (a n) (T n) (ε n) (d*Real.log n) C (f n)
      (ha n) hnr (hε n) hC (hE n) hnc hnH hns hnf
    have hh' := div_le_div_of_nonneg_right hh hlog.le
    have heq : spectralEntropy (timedDensity ν (E n) (a n) (T n))
        (timedDensity_psd ν (E n) (a n) (T n)).isHermitian /Real.log n
        -d*partMass (a n) (f n) 1 =
      (spectralEntropy (timedDensity ν (E n) (a n) (T n))
        (timedDensity_psd ν (E n) (a n) (T n)).isHermitian
        -partMass (a n) (f n) 1*(d*Real.log n))/Real.log n := by
      field_simp
    rw [heq,abs_div,abs_of_nonneg hlog.le]
    exact hh' 
  have hdiff : Tendsto (fun n=>spectralEntropy (timedDensity ν (E n) (a n) (T n))
      (timedDensity_psd ν (E n) (a n) (T n)).isHermitian /Real.log n
        -d*partMass (a n) (f n) 1) atTop (𝓝 0) :=
    squeeze_zero_norm' he herror
  have hs:=hdiff.add (hp.const_mul d)
  simpa using hs

#print axioms partAmp_restrictedLaw
#print axioms timedEntropy_scale
#print axioms timedEntropy_log_limit
end FractalFiniteInfoEntropy
