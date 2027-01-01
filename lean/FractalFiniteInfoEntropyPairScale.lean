import FractalFiniteInfoEntropyBinKernel

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R K : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype K] [DecidableEq K] [Nonempty K]

def pairProb (a:S→ℂ) (b:R→ℂ) (P:S→R→Prop) [∀ i j,Decidable (P i j)] : ℝ :=
  ∑ i,∑ j,if P i j then Complex.normSq (a i)*Complex.normSq (b j) else 0

/-- Actual marginal entropy at a true product-energy threshold,
with an error that is linear in ambiguous bin pairs. Thus no joint
Gaussian law is required as an entropy premise. -/
theorem left_bins_pair_scale (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T ε L C:ℝ) (f:R→K) (g:K→S→Fin 3)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hr:∀ r,0<partMass b f r) (hg:∀ r s,0<partMass a (g r) s)
    (hε:0≤ε) (hC:0≤C) (hL:0≤L) (hE:Function.Injective E)
    (hcol:∑ i,Complex.normSq (a i)^2≤Real.exp (C-L))
    (hH:entropy (fun i=>Complex.normSq (a i))≤L+C)
    (hslow:∀ r i j,g r i=0 → g r j=0 →
      ‖timingChar (marginalClock ν F (partAmp b f r)) (T*(E i-E j))-1‖≤ε)
    (hfast:∀ r i j,g r i=1 → g r j=1 → i≠j →
      ‖timingChar (marginalClock ν F (partAmp b f r)) (T*(E i-E j))‖≤ε)
    (P:S→R→Prop) [∀ i j,Decidable (P i j)]
    (hPslow:∀ i j,g (f j) i=0 → ¬P i j)
    (hPfast:∀ i j,g (f j) i=1 → P i j) :
    |spectralEntropy (leftReduction (timedJoint ν E F a b T))
        (timedLeft_psd ν E F a b T).isHermitian-pairProb a b P*L|≤
      Real.log (Fintype.card K:ℝ)+Real.log 3+
        leftShellMass a b f g*(Real.log (Fintype.card S:ℝ)+L)+
      entropyError (Fintype.card S) ε+2*C+2 := by
  let H:=spectralEntropy (leftReduction (timedJoint ν E F a b T)) (timedLeft_psd ν E F a b T).isHermitian
  let p:=pairProb a b P
  let m:=leftFastMass a b f g
  let q:=leftShellMass a b f g
  have h₁:=left_bins_scale ν E F a b T ε L C f g ha hb hr hg hε hC hE hcol hH hslow hfast
  have h₂:=binFast_pair_sandwich a b f g P hPslow hPfast
  change m≤p ∧ p≤m+q at h₂
  have hd : |m*L-p*L|≤q*L := by
    rw [←sub_mul,abs_mul,abs_of_nonneg hL,abs_of_nonpos (sub_nonpos.mpr h₂.1)]
    apply mul_le_mul_of_nonneg_right _ hL
    linarith [h₂.2]
  change |H-p*L|≤_
  rw [show H-p*L=(H-m*L)+(m*L-p*L) by ring]
  apply (abs_add_le _ _).trans
  change |H-m*L|≤_ at h₁
  nlinarith [add_le_add h₁ hd]

lemma right_entropy_swap (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T:ℝ) :
    spectralEntropy (rightReduction (timedJoint ν E F a b T))
      (timedRight_psd ν E F a b T).isHermitian=
    spectralEntropy (leftReduction (timedJoint ν F E b a T))
      (timedLeft_psd ν F E b a T).isHermitian := by
  rw [←rootEntropy_charpoly,←rootEntropy_charpoly,timedRight_clock,timedLeft_clock]

lemma pairProb_swap (a:S→ℂ) (b:R→ℂ) (P:S→R→Prop) [∀ i j,Decidable (P i j)] :
    pairProb b a (fun j i=>P i j)=pairProb a b P := by
  unfold pairProb
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm (Complex.normSq (b j))]

/-- Three explicit entropy residual estimates combine into a quantitative
actual QMI profile. The same physical product-threshold probability
sets the leading term, with L_A+L_B-L_J spectral entropy scales. -/
theorem qmi_pair_residual (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T p L_A L_B L_J errA errB errJ:ℝ)
    (hA:|spectralEntropy (leftReduction (timedJoint ν E F a b T))
      (timedLeft_psd ν E F a b T).isHermitian-p*L_A|≤errA)
    (hB:|spectralEntropy (rightReduction (timedJoint ν E F a b T))
      (timedRight_psd ν E F a b T).isHermitian-p*L_B|≤errB)
    (hJ:|spectralEntropy (timedJoint ν E F a b T)
      (timedJoint_psd ν E F a b T).isHermitian-p*L_J|≤errJ) :
    |observedQMI ν E F a b T-p*(L_A+L_B-L_J)|≤errA+errB+errJ := by
  unfold observedQMI
  rw [abs_le] at hA hB hJ ⊢
  constructor <;> linarith [hA.1,hA.2,hB.1,hB.2,hJ.1,hJ.2]

#print axioms left_bins_pair_scale
#print axioms right_entropy_swap
#print axioms qmi_pair_residual
end FractalFiniteInfoEntropy
