import FractalFiniteInfoEntropyNormalSum

noncomputable section
open Classical Finset Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalEntropyFinite
set_option backward.isDefEq.respectTransparency false
variable {S:Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Symmetric log cut with a positive margin. -/
def jointLogClass (s m z:ℝ) : Fin 3:=if z+s≤ -m then 0 else if m≤z+s then 1 else 2

lemma jointLog_slow (s m z:ℝ) (h:jointLogClass s m z=0) : z+s≤ -m:=by
  unfold jointLogClass at h
  split_ifs at h <;> first | assumption | contradiction

lemma jointLog_fast (s m z:ℝ) (h:jointLogClass s m z=1) : m≤z+s:=by
  unfold jointLogClass at h
  split_ifs at h <;> first | assumption | contradiction

lemma jointLog_shell (s m z:ℝ) (h:jointLogClass s m z=2) : |z+s|<m:=by
  unfold jointLogClass at h
  split_ifs at h <;> try contradiction
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma jointLog_contains_interval (s m:ℝ) (hm:0<m) (t:Fin 3) :
    ∃ u v:ℝ,u<v ∧ ∀ x,u<x → x<v → jointLogClass s m x=t := by
  fin_cases t
  · refine ⟨-m-s-1,-m-s,by linarith,fun x _ hx=>?_⟩
    simp [jointLogClass,show x+s≤ -m by linarith]
  · refine ⟨m-s,m-s+1,by linarith,fun x hx _=>?_⟩
    simp [jointLogClass,show ¬x+s≤ -m by linarith,show m≤x+s by linarith]
  · refine ⟨-m-s,m-s,by linarith,fun x hx hy=>?_⟩
    simp [jointLogClass,show ¬x+s≤ -m by linarith,show ¬m≤x+s by linarith]

/-- Joint spectral entropy finite estimate. The leading term is the
actual fast-sign probability times the spectral Shannon log scale. -/
theorem jointLog_entropy_residual (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (E:S→ℝ) (a:S→ℂ) (Z:S→ℝ)
    (T scale s m c C L C0:ℝ) (hT:0<T) (hscale:0<scale)
    (hm:0<m) (hc:0<c) (hC:0≤C) (hL:0≤L) (hC0:0≤C0)
    (ha:∑ i,Complex.normSq (a i)=1) (hE:Function.Injective E)
    (hcol:∑ i,Complex.normSq (a i)^2≤Real.exp (C0-L))
    (hH:entropy (fun i=>Complex.normSq (a i))≤L+C0)
    (hlog:∀ i,T* |E i|=Real.exp (scale*(Z i+s)))
    (hgap:∀ i j,i≠j → c*max |E i| |E j|≤|E i-E j|)
    (hsmall:∀ u,‖timingChar ν u-1‖≤C* |u|)
    (hlarge:∀ u,u≠0 → ‖timingChar ν u‖≤C/|u|)
    (hr:∀ t,0<partMass a (jointLogClass s m∘Z) t) :
    let p:=∑ i,if 0<Z i+s then Complex.normSq (a i) else 0
    let q:=∑ i,if |Z i+s|<m then Complex.normSq (a i) else 0
    |spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian-p*L|≤
      Real.log 3+q*(Real.log (Fintype.card S:ℝ)+L)+
      entropyError (Fintype.card S) (logKernelError C c scale m)+2*C0+2 := by
  dsimp only
  let f:=jointLogClass s m∘Z
  let ε:=logKernelError C c scale m
  have herr:0≤ε:=le_trans (by positivity) (le_max_left _ _)
  have hslow (i j:S) (hi:f i=0) (hj:f j=0) :
      ‖timingChar ν (T*(E i-E j))-1‖≤ε := by
    have hi':T* |E i|≤Real.exp (-scale*m):=by rw [hlog]; exact Real.exp_le_exp.mpr (by nlinarith [jointLog_slow s m (Z i) hi])
    have hj':T* |E j|≤Real.exp (-scale*m):=by rw [hlog]; exact Real.exp_le_exp.mpr (by nlinarith [jointLog_slow s m (Z j) hj])
    have hu:|T*(E i-E j)|≤2*Real.exp (-scale*m):=by
      rw [abs_mul,abs_of_pos hT]
      nlinarith [mul_le_mul_of_nonneg_left (abs_sub (E i) (E j)) hT.le]
    calc
      _≤C* |T*(E i-E j)|:=hsmall _
      _≤C*(2*Real.exp (-scale*m)):=mul_le_mul_of_nonneg_left hu hC
      _=2*C*Real.exp (-scale*m):=by ring
      _≤ε:=le_max_left _ _
  have hfast (i j:S) (hi:f i=1) (hj:f j=1) (hij:i≠j) :
      ‖timingChar ν (T*(E i-E j))‖≤ε := by
    have hi':Real.exp (scale*m)≤T* |E i|:=by rw [hlog]; exact Real.exp_le_exp.mpr (by nlinarith [jointLog_fast s m (Z i) hi])
    have hu:c*Real.exp (scale*m)≤|T*(E i-E j)|:=by
      rw [abs_mul,abs_of_pos hT]
      have h1:=mul_le_mul_of_nonneg_left (hgap i j hij) hT.le
      have h2:=mul_le_mul_of_nonneg_left (le_max_left |E i| |E j|) hc.le
      have h3:=mul_le_mul_of_nonneg_left h2 hT.le
      have h4:=mul_le_mul_of_nonneg_left hi' hc.le
      nlinarith
    calc
      _≤C/|T*(E i-E j)|:=hlarge _ (abs_pos.mp (lt_of_lt_of_le (by positivity) hu))
      _≤C/(c*Real.exp (scale*m)):=div_le_div_of_nonneg_left hC (by positivity) hu
      _≤ε:=le_max_right _ _
  have h:=timedEntropy_scale ν E a T ε L C0 f ha hr herr hC0 hE hcol hH hslow hfast
  let p:=∑ i,if 0<Z i+s then Complex.normSq (a i) else 0
  let q:=∑ i,if |Z i+s|<m then Complex.normSq (a i) else 0
  have h1:partMass a f 1≤p:=by
    unfold partMass p
    apply sum_le_sum
    intro i _
    by_cases hh:f i=1
    · simp [hh,hm.trans_le (jointLog_fast s m (Z i) hh)]
    · simp only [hh,ite_false]
      exact ite_nonneg (Complex.normSq_nonneg _) le_rfl
  have h2:p≤partMass a f 1+partMass a f 2:=by
    unfold p partMass
    rw [←Finset.sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hh : f i=0∨f i=1∨f i=2 := by generalize f i=t; fin_cases t <;> simp
    rcases hh with h0|h1|h2
    · have hnot:¬0<Z i+s:=by linarith [jointLog_slow s m (Z i) h0]
      simp [h0,hnot]
    · simp [h1,hm.trans_le (jointLog_fast s m (Z i) h1)]
    · by_cases hp:0<Z i+s <;> simp [h2,hp,Complex.normSq_nonneg]
  have hq:partMass a f 2≤q:=by
    unfold partMass q
    apply sum_le_sum
    intro i _
    by_cases hh:f i=2
    · simp [hh,jointLog_shell s m (Z i) hh]
    · simp only [hh,ite_false]
      exact ite_nonneg (Complex.normSq_nonneg _) le_rfl
  have hp : |partMass a f 1*L-p*L|≤q*L:=by
    rw [←sub_mul,abs_mul,abs_of_nonneg hL,abs_of_nonpos (sub_nonpos.mpr h1)]
    apply mul_le_mul_of_nonneg_right _ hL
    linarith
  change |spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian-p*L|≤_
  rw [show spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian-p*L=
    (spectralEntropy (timedDensity ν E a T) (timedDensity_psd ν E a T).isHermitian-partMass a f 1*L)+
    (partMass a f 1*L-p*L) by ring]
  apply (abs_add_le _ _).trans
  have hlogcard:0≤Real.log (Fintype.card S:ℝ):=Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hh:=mul_le_mul_of_nonneg_right hq hlogcard
  change _≤Real.log 3+q*(Real.log (Fintype.card S:ℝ)+L)+entropyError (Fintype.card S) ε+2*C0+2
  nlinarith

#print axioms jointLog_contains_interval
#print axioms jointLog_entropy_residual
end FractalFiniteInfoEntropy
