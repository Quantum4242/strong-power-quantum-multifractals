import FractalFiniteInfoEntropyLogPhysical

noncomputable section
open Classical Finset MeasureTheory Filter
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite FractalDensityMarginals
set_option backward.isDefEq.respectTransparency false
variable {S R:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R] [Nonempty R]

/-- Concrete physical bin endpoint, with only explicit probabilities of
the joint-log strip and the opposite-log tails in the residual. -/
theorem logBins_left_residual (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (X:S→ℝ) (Y:R→ℝ)
    (T scale s m l w c C L C0:ℝ) (k:ℕ) (hw:0<w) (hT:0<T) (hscale:0<scale)
    (hm:0<m) (hc:0<c) (hC:0≤C) (hL:0≤L) (hC0:0≤C0)
    (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hE:Function.Injective E)
    (hcol:∑ i,Complex.normSq (a i)^2≤Real.exp (C0-L))
    (hH:entropy (fun i=>Complex.normSq (a i))≤L+C0)
    (hlog:∀ i j,T* |E i| * |F j|=Real.exp (scale*(X i+Y j+s)))
    (hgap:∀ i j,i≠j → c*max |E i| |E j|≤|E i-E j|)
    (hsmall:∀ u,‖timingChar ν u-1‖≤C* |u|)
    (hlarge:∀ u,u≠0 → ‖timingChar ν u‖≤C/|u|)
    (hr:∀ r,0<partMass b (logBin l w k hw∘Y) r)
    (hg:∀ (r:Fin (k+2)),binGood r → ∀ t,0<partMass a (fun i=>localBinClass l w s m r (X i)) t) :
    let p:=pairProb a b (fun i j=>0<X i+Y j+s)
    let q:=(∑ j,if Y j<l∨l+k*w≤Y j then Complex.normSq (b j) else 0)+
      (∑ i,∑ j,if |X i+Y j+s|<m+w then Complex.normSq (a i)*Complex.normSq (b j) else 0)
    |spectralEntropy (leftReduction (timedJoint ν E F a b T))
      (timedLeft_psd ν E F a b T).isHermitian-p*L|≤
      Real.log (k+2:ℝ)+Real.log 3+q*(Real.log (Fintype.card S:ℝ)+L)+
      entropyError (Fintype.card S) (logKernelError C c scale m)+2*C0+2 := by
  dsimp only
  let f:=logBin l w k hw∘Y
  let g:=fun (r:Fin (k+2)) i=>localBinClass l w s m r (X i)
  let err:=logKernelError C c scale m
  let p:=pairProb a b (fun i j=>0<X i+Y j+s)
  let q:=leftShellMass a b f g
  let H:=spectralEntropy (leftReduction (timedJoint ν E F a b T))
      (timedLeft_psd ν E F a b T).isHermitian
  have herr:0≤err:=le_trans (by positivity) (le_max_left _ _)
  have hslow r (h:binGood r) := (logBin_kernel_bounds ν E F b X Y T scale s m l w c C k hw hT hscale hc hC hlog hgap hsmall hlarge r h (hr r)).1
  have hfast r (h:binGood r) := (logBin_kernel_bounds ν E F b X Y T scale s m l w c C k hw hT hscale hc hC hlog hgap hsmall hlarge r h (hr r)).2
  have hbin:=left_bins_scale_good ν E F a b T err L C0 f g binGood ha hb hr hg
      (fun r h i=>by simp [g,localBinClass,h]) herr hC0 hE hcol hH hslow hfast
  have hp:=binFast_pair_sandwich a b f g (fun i j=>0<X i+Y j+s)
      (fun i j h=>by have hh:=logBin_pair_slow l w s m k hw (X i) (Y j) h; linarith)
      (fun i j h=>hm.trans_le (logBin_pair_fast l w s m k hw (X i) (Y j) h))
  change leftFastMass a b f g≤p ∧ p≤leftFastMass a b f g+q at hp
  have hd : |leftFastMass a b f g*L-p*L|≤q*L := by
    rw [←sub_mul,abs_mul,abs_of_nonneg hL,abs_of_nonpos (sub_nonpos.mpr hp.1)]
    apply mul_le_mul_of_nonneg_right _ hL
    linarith [hp.2]
  have hq :=logBin_shell_mass_bound a b X Y l w s m k hw ha
  have hz : 0≤Real.log (Fintype.card S:ℝ)+L:=add_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) hL
  have hbin' : |H-leftFastMass a b f g*L|≤Real.log (k+2:ℝ)+Real.log 3+q*Real.log (Fintype.card S:ℝ)+
      entropyError (Fintype.card S) err+2*C0+2 := by simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using hbin
  have hsum:=add_le_add hbin' hd
  have hfinal:=mul_le_mul_of_nonneg_right hq hz
  change |H-p*L|≤_
  rw [show H-p*L=(H-leftFastMass a b f g*L)+(leftFastMass a b f g*L-p*L) by ring]
  apply (abs_add_le _ _).trans
  nlinarith

#print axioms logBins_left_residual
end FractalFiniteInfoEntropy
