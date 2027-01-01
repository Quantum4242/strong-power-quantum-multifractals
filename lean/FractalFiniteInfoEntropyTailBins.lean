import FractalFiniteInfoEntropyPairScale

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R K : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype K] [DecidableEq K] [Nonempty K]
/-- Finite physical left-cut entropy estimate by opposite-clock bins.
Each bin has its own local slow/fast/shell partition; the single finite
classical flag overhead is at most log(number of bins). -/
theorem left_bins_scale_good (ν:Measure ℝ) [IsProbabilityMeasure ν] (E:S→ℝ) (F:R→ℝ)
    (a:S→ℂ) (b:R→ℂ) (T ε L C:ℝ) (f:R→K) (g:K→S→Fin 3) (good:K→Prop) [DecidablePred good]
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hr:∀ r,0<partMass b f r) (hg:∀ r,good r → ∀ s,0<partMass a (g r) s) (htail:∀ r,¬good r → ∀ i,g r i=2)
    (hε:0≤ε) (hC:0≤C) (hE:Function.Injective E)
    (hcol:∑ i,Complex.normSq (a i)^2≤Real.exp (C-L))
    (hH:entropy (fun i=>Complex.normSq (a i))≤L+C)
    (hslow:∀ r,good r → ∀ i j,g r i=0 → g r j=0 → 
      ‖timingChar (marginalClock ν F (partAmp b f r)) (T*(E i-E j))-1‖≤ε)
    (hfast:∀ r,good r → ∀ i j,g r i=1 → g r j=1 → i≠j → 
      ‖timingChar (marginalClock ν F (partAmp b f r)) (T*(E i-E j))‖≤ε) :
    |spectralEntropy (leftReduction (timedJoint ν E F a b T))
        (timedLeft_psd ν E F a b T).isHermitian-leftFastMass a b f g*L|≤
      Real.log (Fintype.card K:ℝ)+Real.log 3+
        leftShellMass a b f g*Real.log (Fintype.card S:ℝ)+
      entropyError (Fintype.card S) ε+2*C+2 := by
  let w:=partMass b f
  let h:=fun r=>spectralEntropy (leftReduction (timedJoint ν E F a (partAmp b f r) T))
        (timedLeft_psd ν E F a (partAmp b f r) T).isHermitian
  let H:=spectralEntropy (leftReduction (timedJoint ν E F a b T)) (timedLeft_psd ν E F a b T).isHermitian
  have hw : ∀ r,0≤w r:=fun r=>(hr r).le
  have hs:∑ r,w r=1:=(partMass_sum b f).trans hb
  have hbnd (r:K): |h r-partMass a (g r) 1*L|≤Real.log 3+
      partMass a (g r) 2*Real.log (Fintype.card S:ℝ)+entropyError (Fintype.card S) ε+2*C+2 := by
    let μ:=marginalClock ν F (partAmp b f r)
    letI:=marginalClock_prob ν F (partAmp b f r) (partAmp_norm b f r (hr r))
    have he : h r=spectralEntropy (timedDensity μ E a T) (timedDensity_psd μ E a T).isHermitian:=by
      unfold h
      rw [←rootEntropy_charpoly,←rootEntropy_charpoly,timedLeft_clock]
    by_cases hgood:good r
    · have ht:=timedEntropy_scale μ E a T ε L C (g r) ha (hg r hgood) hε hC hE hcol hH
        (hslow r hgood) (hfast r hgood)
      rwa [he]
    · have h1 : partMass a (g r) 1=0:=by simp [partMass,htail r hgood]
      have h2 : partMass a (g r) 2=1:=by simp [partMass,htail r hgood,ha]
      rw [he,h1,h2,zero_mul,sub_zero,one_mul,abs_of_nonneg (timedEntropy_nonneg μ E a T ha)]
      have H:=timedEntropy_le_log μ E a T ha
      have hlog : 0≤Real.log 3:=Real.log_nonneg (by norm_num)
      have herr : 0≤entropyError (Fintype.card S) ε:=by
        unfold entropyError
        have hl : 0≤Real.log (Fintype.card S:ℝ):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
        positivity
      linarith
  have hsum : |(∑ r,w r*h r)-leftFastMass a b f g*L|≤
      Real.log 3+leftShellMass a b f g*Real.log (Fintype.card S:ℝ)+
      entropyError (Fintype.card S) ε+2*C+2 := by
    unfold leftFastMass leftShellMass
    rw [Finset.sum_mul,←Finset.sum_sub_distrib]
    calc
      _≤∑ r,|w r*h r-w r*partMass a (g r) 1*L|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ r,w r*(Real.log 3+partMass a (g r) 2*Real.log (Fintype.card S:ℝ)+
          entropyError (Fintype.card S) ε+2*C+2):=by
        apply sum_le_sum
        intro r _
        rw [mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (hw r)]
        exact mul_le_mul_of_nonneg_left (hbnd r) (hw r)
      _=_:=by
        simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hs,one_mul]
        simp_rw [←mul_assoc,←Finset.sum_mul]
        rfl
  have hsand:=left_bins_entropy ν E F a b T f hr ha hb
  dsimp only at hsand
  change (∑ r,w r*h r)≤H ∧ H≤entropy w+∑ r,w r*h r at hsand
  have hflag:=entropy_le_log_card w hw hs
  have hlog:0≤Real.log (Fintype.card K:ℝ):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  rw [abs_le] at hsum ⊢
  change _≤H-leftFastMass a b f g*L ∧ H-leftFastMass a b f g*L≤_
  exact ⟨by linarith [hsum.1,hsand.1],by linarith [hsum.2,hsand.2,hflag]⟩


#print axioms left_bins_scale_good
end FractalFiniteInfoEntropy
