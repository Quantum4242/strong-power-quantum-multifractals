import FractalArithmeticTraceLimit
noncomputable section
open Finset Classical MeasureTheory
open scoped BigOperators ComplexConjugate Matrix
namespace FractalArithmetic
open FractalTimeGrouping FractalCesaro
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {S L:Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]

/-- Shell deletion measured in trace norm. The underlying estimate is
the dimension-free rank-one-wave shell deletion inequality, evaluated
in the error matrix's eigenbasis. -/
theorem traceNorm_weighted_shell_le (B:Matrix S L ℂ) (p:L→ℝ) (e:L→ℝ) (T:ℝ)
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (P:L→Prop) [DecidablePred P] (g:ℝ→ℝ) (hg:Integrable g)
    (h:(B*kernel e (fun z=>weightedKernel g (T*z))*Bᴴ-
      B*weightedMaskedKernel e P T g*Bᴴ).IsHermitian):
    hermitianTraceNorm _ h≤(2*Real.sqrt (∑ k,if P k then 0 else p k))*∫ t,|g t| := by
  let F:=kernel e (fun z=>weightedKernel g (T*z))
  let G:=weightedMaskedKernel e P T g
  let A:=B*F*Bᴴ-B*G*Bᴴ
  let U:=diagonalizingReadout A h
  let W:=U*B
  have hU:=diagonalizingReadout_isometry A h
  have hW:Wᴴ*W=Matrix.diagonal (fun k=>(p k:ℂ)):=by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Uᴴ U B,hU,Matrix.one_mul,hgram]
  have he:U*A*Uᴴ=W*F*Wᴴ-W*G*Wᴴ:=by
    unfold A W
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change hermitianTraceNorm A h≤_
  rw [traceNorm_diagonalizing A h]
  change (∑ x,‖(U*A*Uᴴ) x x‖)≤_
  rw [he]
  exact weighted_shell_l1 W p e T hp hW hs P g hg

/-- Full finite-window trace-norm bound, in distinct energy cardinality
rather than the number of words. The smooth timing-law constants are
exactly the first-moment and Fourier bounds already proved. -/
theorem traceNorm_weighted_grouped_threshold (B:Matrix S L ℂ) (p:L→ℝ) (e:L→ℝ) (T u v c Cs Cf:ℝ)
    (g:ℝ→ℝ) (hg:Integrable g)
    (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c) (hCs:0≤Cs) (hCf:0≤Cf)
    (hslow:∀ z,‖weightedKernel g z-weightedKernel g 0‖≤Cs*|z|)
    (hfast:∀ z,|z| *‖weightedKernel g z‖≤Cf)
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (hgap:∀ k l,e k≠e l→c*max |e k| |e l|≤|e k-e l|)
    (h:(B*kernel e (fun z=>weightedKernel g (T*z))*Bᴴ-
        B*weightedHybridKernel e (fun k=>T*|e k|≤u) (fun k=>v≤T*|e k|) g*Bᴴ).IsHermitian):
    hermitianTraceNorm _ h≤
      (2*Real.sqrt (∑ k,if T*|e k|≤u∨v≤T*|e k| then 0 else p k))*(∫ t,|g t|)+
      (Fintype.card L:ℝ)*max (2*Cs*u) (Cf/(c*v)) := by
  let F:=kernel e (fun z=>weightedKernel g (T*z))
  let G:=weightedHybridKernel e (fun k=>T*|e k|≤u) (fun k=>v≤T*|e k|) g
  let A:=B*F*Bᴴ-B*G*Bᴴ
  let U:=diagonalizingReadout A h
  let W:=U*B
  have hU:=diagonalizingReadout_isometry A h
  have hW:Wᴴ*W=Matrix.diagonal (fun k=>(p k:ℂ)):=by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Uᴴ U B,hU,Matrix.one_mul,hgram]
  have he:U*A*Uᴴ=W*F*Wᴴ-W*G*Wᴴ:=by
    unfold A W
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change hermitianTraceNorm A h≤_
  rw [traceNorm_diagonalizing A h]
  change (∑ x,‖(U*A*Uᴴ) x x‖)≤_
  rw [he]
  exact weighted_grouped_threshold W p e T u v c Cs Cf g hg hT hu hv hc hCs hCf hslow hfast hp hW hs hgap

#print axioms traceNorm_weighted_shell_le
#print axioms traceNorm_weighted_grouped_threshold
end FractalArithmetic
