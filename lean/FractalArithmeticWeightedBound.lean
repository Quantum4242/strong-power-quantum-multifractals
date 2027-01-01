import FractalArithmeticWeighted
noncomputable section
open Finset Classical MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate Matrix
namespace FractalTimeGrouping
open FractalCesaro FractalWindowKernel
variable {X L:Type*} [Fintype X] [Fintype L] [DecidableEq L]

def weightedHybridKernel (e:L→ℝ) (P Q:L→Prop) [DecidablePred P] [DecidablePred Q] (g:ℝ→ℝ):Matrix L L ℂ :=
  fun k l=>if (P k∧P l)∨(Q k∧Q l∧e k=e l) then weightedKernel g 0 else 0

theorem weighted_hybrid_kernel_bound (e:L→ℝ) (T u v c Cs Cf:ℝ) (g:ℝ→ℝ)
    (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c) (hCs:0≤Cs) (hCf:0≤Cf)
    (hslow:∀ z,‖weightedKernel g z-weightedKernel g 0‖≤Cs*|z|)
    (hfast:∀ z,|z| *‖weightedKernel g z‖≤Cf)
    (hgap:∀ k l,e k≠e l→c*max |e k| |e l|≤|e k-e l|) (k l:L):
    ‖weightedMaskedKernel e (fun k=>T*|e k|≤u∨v≤T*|e k|) T g k l-
      weightedHybridKernel e (fun k=>T*|e k|≤u) (fun k=>v≤T*|e k|) g k l‖≤max (2*Cs*u) (Cf/(c*v)) := by
  let P:L→Prop:=fun k=>T*|e k|≤u
  let Q:L→Prop:=fun k=>v≤T*|e k|
  have hn:0≤max (2*Cs*u) (Cf/(c*v)):=by positivity
  change ‖(if (P k∨Q k)∧(P l∨Q l) then weightedKernel g (T*(e k-e l)) else 0)-
      (if (P k∧P l)∨(Q k∧Q l∧e k=e l) then weightedKernel g 0 else 0)‖≤_
  by_cases hret:(P k∨Q k)∧(P l∨Q l)
  · rw [if_pos hret]
    by_cases hslow':P k∧P l
    · rw [if_pos (Or.inl hslow')]
      calc
        _≤Cs*|T*(e k-e l)|:=hslow _
        _≤Cs*(T*(|e k|+|e l|)):=by rw [abs_mul,abs_of_pos hT]; gcongr; exact abs_sub _ _
        _≤2*Cs*u:=by
          have hk:=hslow'.1
          have hl:=hslow'.2
          dsimp [P] at hk hl
          rw [mul_add]
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hk hl) hCs]
        _≤_:=le_max_left _ _
    · by_cases he:e k=e l
      · have hk:Q k:=by
          rcases hret.1 with hk|hk
          · have hl:P l:=by simpa [P,he] using hk
            exact False.elim (hslow' ⟨hk,hl⟩)
          · exact hk
        have hl:Q l:=by simpa [Q,he] using hk
        rw [if_pos (Or.inr ⟨hk,hl,he⟩),sub_eq_zero.mpr he,mul_zero,sub_self,norm_zero]
        exact hn
      · have hf:Q k∨Q l:=by tauto
        have hnot:¬((P k∧P l)∨(Q k∧Q l∧e k=e l)):=by tauto
        rw [if_neg hnot,sub_zero]
        have hm:v≤T*max |e k| |e l|:=by
          rcases hf with h|h
          · exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hT.le)
          · exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le)
        have hd:c*v≤|T*(e k-e l)|:=by
          rw [abs_mul,abs_of_pos hT]
          calc
            _≤c*(T*max |e k| |e l|):=mul_le_mul_of_nonneg_left hm hc.le
            _=T*(c*max |e k| |e l|):=by ring
            _≤_:=mul_le_mul_of_nonneg_left (hgap k l he) hT.le
        apply le_trans _ (le_max_right _ _)
        apply (le_div_iff₀ (mul_pos hc hv)).mpr
        calc
          _≤|T*(e k-e l)| *‖weightedKernel g (T*(e k-e l))‖:=by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
          _≤Cf:=hfast _
  · have hnot:¬((P k∧P l)∨(Q k∧Q l∧e k=e l)):=by tauto
    rw [if_neg hret,if_neg hnot,sub_zero,norm_zero]
    exact hn

theorem weighted_grouped_threshold (B:Matrix X L ℂ) (p:L→ℝ) (e:L→ℝ) (T u v c Cs Cf:ℝ)
    (g:ℝ→ℝ) (hg:Integrable g)
    (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c) (hCs:0≤Cs) (hCf:0≤Cf)
    (hslow:∀ z,‖weightedKernel g z-weightedKernel g 0‖≤Cs*|z|)
    (hfast:∀ z,|z| *‖weightedKernel g z‖≤Cf)
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (hgap:∀ k l,e k≠e l→c*max |e k| |e l|≤|e k-e l|):
    (∑ x,‖sandwichDiag B (kernel e (fun z=>weightedKernel g (T*z))) x-
      sandwichDiag B (weightedHybridKernel e (fun k=>T*|e k|≤u) (fun k=>v≤T*|e k|) g) x‖)≤
      (2*Real.sqrt (∑ k,if T*|e k|≤u∨v≤T*|e k| then 0 else p k))*(∫ t,|g t|)+
      (Fintype.card L:ℝ)*max (2*Cs*u) (Cf/(c*v)) := by
  let P:L→Prop:=fun k=>T*|e k|≤u∨v≤T*|e k|
  let F:=kernel e (fun z=>weightedKernel g (T*z))
  let G:=weightedMaskedKernel e P T g
  let H:=weightedHybridKernel e (fun k=>T*|e k|≤u) (fun k=>v≤T*|e k|) g
  have hb (k:L):∑ x,Complex.normSq (B x k)=p k:=by
    have hh:=wave_normSq_sum B p hgram (fun j=>if j=k then (1:ℂ) else 0)
    have he (x:X):wave B (fun j=>if j=k then (1:ℂ) else 0) x=B x k:=by
      unfold wave
      simp [mul_ite]
    simp_rw [he] at hh
    simpa [apply_ite,mul_ite] using hh
  have h1:=weighted_shell_l1 B p e T hp hgram hs P g hg
  have h2:=readout_error_grouped B G H p (max (2*Cs*u) (Cf/(c*v))) (by positivity) hb hs
      (weighted_hybrid_kernel_bound e T u v c Cs Cf g hT hu hv hc hCs hCf hslow hfast hgap)
  change (∑ x,‖sandwichDiag B F x-sandwichDiag B H x‖)≤_
  calc
    _≤∑ x,(‖sandwichDiag B F x-sandwichDiag B G x‖+
      ‖sandwichDiag B G x-sandwichDiag B H x‖):=sum_le_sum fun x _=>norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

#print axioms weighted_hybrid_kernel_bound
#print axioms weighted_grouped_threshold
end FractalTimeGrouping
