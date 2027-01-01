import FractalTimeGrouping
noncomputable section
open Finset Classical MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Interval
namespace FractalTimeGrouping
open FractalCesaro FractalPurity FractalDensitySpectrum FractalWindowKernel
variable {L:Type*} [Fintype L] [DecidableEq L]
section Shell
variable {X:Type*} [Fintype X]

def wave (B:Matrix X L ℂ) (v:L→ℂ) (x:X):ℂ := ∑ k,B x k*v k

theorem wave_sub (B:Matrix X L ℂ) (v w:L→ℂ) (x:X):
    wave B v x-wave B w x=wave B (fun k=>v k-w k) x := by
  simp [wave,mul_sub,Finset.sum_sub_distrib]

theorem wave_normSq_sum (B:Matrix X L ℂ) (p:L→ℝ)
    (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (v:L→ℂ):
    ∑ x,Complex.normSq (wave B v x)=∑ k,p k*Complex.normSq (v k) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  simp_rw [←Complex.mul_conj,Complex.ofReal_mul,←Complex.mul_conj,wave,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  have he (l:L): (∑ x:X,B x k*v k*(conj (B x l)*conj (v l))) =
      v k*conj (v l)*(Bᴴ*B) l k := by
    rw [Matrix.mul_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro x hx
    simp only [Matrix.conjTranspose_apply,Complex.star_def]
    ring
  simp_rw [he,hgram,Matrix.diagonal_apply]
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro l hl h
    simp [h]
  · simp

theorem normSq_difference (u v:ℂ):
    |Complex.normSq u-Complex.normSq v|≤‖u-v‖*(‖u‖+‖v‖) := by
  simp only [←Complex.sq_norm]
  rw [show ‖u‖^2-‖v‖^2=(‖u‖-‖v‖)*(‖u‖+‖v‖) by ring,abs_mul,
    abs_of_nonneg (by positivity:0≤‖u‖+‖v‖)]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity)

theorem l1_probability_difference (u v:X→ℂ) (q:ℝ) (hq:0≤q)
    (hu:∑ x,Complex.normSq (u x)≤1) (hv:∑ x,Complex.normSq (v x)≤1)
    (hd:∑ x,Complex.normSq (u x-v x)≤q):
    ∑ x,|Complex.normSq (u x)-Complex.normSq (v x)|≤2*Real.sqrt q := by
  have hh (w:X→ℂ) (hw:∑ x,Complex.normSq (w x)≤1):
      ∑ x,‖u x-v x‖*‖w x‖≤Real.sqrt q := by
    have hc:=Finset.sum_mul_sq_le_sq_mul_sq univ (fun x:X=>‖u x-v x‖) (fun x:X=>‖w x‖)
    simp_rw [Complex.sq_norm] at hc
    have hb:=mul_le_mul hd hw (sum_nonneg fun x _=>Complex.normSq_nonneg _) hq
    rw [mul_one] at hb
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hq]
    exact hc.trans hb
  calc
    _≤∑ x,‖u x-v x‖*(‖u x‖+‖v x‖):=sum_le_sum fun x _=>normSq_difference (u x) (v x)
    _≤_:=by
      simp_rw [mul_add,Finset.sum_add_distrib]
      linarith [hh u hu,hh v hv]

/-- Deleting a spectral shell changes the readout probability vector at most
2√(shell probability), uniformly for every time. -/
theorem remove_shell_l1 (B:Matrix X L ℂ) (p:L→ℝ) (hp:∀ k,0≤p k)
    (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (P:L→Prop) [DecidablePred P] (v:L→ℂ) (hv:∀ k,Complex.normSq (v k)=1):
    (∑ x,|Complex.normSq (wave B v x)-Complex.normSq (wave B (fun k=>if P k then v k else 0) x)|)≤
      2*Real.sqrt (∑ k,if P k then 0 else p k) := by
  apply l1_probability_difference
  · exact sum_nonneg fun k _=>by split_ifs <;> simp [hp]
  · rw [wave_normSq_sum B p hgram]
    simp [hv,hs]
  · rw [wave_normSq_sum B p hgram]
    calc
      _≤∑ k,p k:=sum_le_sum fun k _=>by by_cases h:P k <;> simp [h,hv,hp]
      _=1:=hs
  · simp_rw [wave_sub]
    rw [wave_normSq_sum B p hgram]
    apply sum_le_sum
    intro k hk
    by_cases h:P k <;> simp [h,hv]

def maskedWave (B:Matrix X L ℂ) (e:L→ℝ) (P:L→Prop) [DecidablePred P]
    (t:ℝ) (x:X):ℂ := wave B (fun k=>if P k then phase (e k) t else 0) x

def maskedKernel (e:L→ℝ) (P:L→Prop) [DecidablePred P] (T:ℝ):Matrix L L ℂ :=
  fun k l=>if P k∧P l then avg (phase (e k-e l)) T else 0

theorem maskedWave_continuous (B:Matrix X L ℂ) (e:L→ℝ) (P:L→Prop) [DecidablePred P]
    (x:X):Continuous (fun t=>maskedWave B e P t x) := by
  unfold maskedWave wave
  apply continuous_finsetSum
  intro k hk
  apply continuous_const.mul
  by_cases h:P k
  · simp only [h,if_true]; exact continuous_phase _
  · simpa [h] using (continuous_const : Continuous (fun _:ℝ=>(0:ℂ)))

theorem maskedWave_expand (B:Matrix X L ℂ) (e:L→ℝ) (P:L→Prop) [DecidablePred P]
    (t:ℝ) (x:X):
    (Complex.normSq (maskedWave B e P t x):ℂ)=
      ∑ k,∑ l,if P k∧P l then
        B x k*conj (B x l)*phase (e k-e l) t else 0 := by
  rw [←Complex.mul_conj]
  unfold maskedWave wave
  simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro l hl
  by_cases h:P k <;> by_cases h':P l <;> simp [h,h']
  rw [←phase_sub]
  ring

theorem maskedWindow_exact (B:Matrix X L ℂ) (e:L→ℝ) (P:L→Prop) [DecidablePred P]
    (T:ℝ) (x:X):
    avg (fun t=>(Complex.normSq (maskedWave B e P t x):ℂ)) T =
      sandwichDiag B (maskedKernel e P T) x := by
  simp_rw [maskedWave_expand]
  rw [avg_sum]
  · rw [sandwichDiag_sum]
    apply sum_congr rfl
    intro k hk
    rw [avg_sum]
    · apply sum_congr rfl
      intro l hl
      by_cases h:P k∧P l
      · simp [h,maskedKernel,avg_constMul]
      · simp [h,maskedKernel,avg]
    · intro l
      by_cases h:P k∧P l
      · simp only [h,if_true]; exact continuous_const.mul (continuous_phase _)
      · simpa [h] using (continuous_const : Continuous (fun _:ℝ=>(0:ℂ)))
  · intro k
    apply continuous_finsetSum
    intro l hl
    by_cases h:P k∧P l
    · simp only [h,if_true]; exact continuous_const.mul (continuous_phase _)
    · simpa [h] using (continuous_const : Continuous (fun _:ℝ=>(0:ℂ)))

theorem avg_difference_l1 (u v:ℝ→X→ℂ) (T C:ℝ) (hT:0<T)
    (hu:∀ x,Continuous (fun t=>u t x)) (hv:∀ x,Continuous (fun t=>v t x))
    (h:∀ t,∑ x,‖u t x-v t x‖≤C):
    ∑ x,‖avg (fun t=>u t x) T-avg (fun t=>v t x) T‖≤C := by
  have he (x:X):avg (fun t=>u t x) T-avg (fun t=>v t x) T=
      (T:ℂ)⁻¹*∫ t in (0:ℝ)..T,(u t x-v t x) := by
    rw [avg,avg,intervalIntegral.integral_sub ((hu x).intervalIntegrable _ _) ((hv x).intervalIntegrable _ _),mul_sub]
  simp_rw [he,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hT.le,←Finset.mul_sum]
  calc
    _≤T⁻¹*(∑ x,∫ t in (0:ℝ)..T,‖u t x-v t x‖):=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _=>intervalIntegral.norm_integral_le_integral_norm hT.le) (inv_nonneg.mpr hT.le)
    _=T⁻¹*(∫ t in (0:ℝ)..T,∑ x,‖u t x-v t x‖):=by
      rw [intervalIntegral.integral_finsetSum]
      intro x hx
      exact ((hu x).sub (hv x)).norm.intervalIntegrable _ _
    _≤T⁻¹*(∫ _t in (0:ℝ)..T,C):=by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT.le)
      apply intervalIntegral.integral_mono hT.le
      · exact (continuous_finsetSum _ (fun x _=>((hu x).sub (hv x)).norm)).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
      · exact h
    _=C:=by rw [intervalIntegral.integral_const]; simp; field_simp

theorem shell_window_l1 (B:Matrix X L ℂ) (p:L→ℝ) (e:L→ℝ) (T:ℝ)
    (hT:0<T) (hp:∀ k,0≤p k)
    (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (P:L→Prop) [DecidablePred P]:
    (∑ x,‖sandwichDiag B (kernel e (fun g=>avg (phase g) T)) x-
          sandwichDiag B (maskedKernel e P T) x‖)≤
      2*Real.sqrt (∑ k,if P k then 0 else p k) := by
  have he : kernel e (fun g=>avg (phase g) T)=maskedKernel e (fun _=>True) T := by
    ext k l
    simp [kernel,maskedKernel]
  rw [he]
  simp_rw [←maskedWindow_exact]
  apply avg_difference_l1 _ _ _ _ hT
  · intro x; exact (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp (maskedWave_continuous B e (fun _=>True) x)))
  · intro x; exact (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp (maskedWave_continuous B e P x)))
  · intro t
    simp only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,maskedWave,if_true]
    exact remove_shell_l1 B p hp hgram hs P (fun k=>phase (e k) t)
      (fun k=>by rw [←Complex.sq_norm,phase_norm]; norm_num)

theorem masked_hybrid_kernel_bound (e:L→ℝ) (T u v c:ℝ)
    (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c)
    (hgap:∀ k l,e k≠e l→c*max |e k| |e l|≤|e k-e l|) (k l:L):
    ‖maskedKernel e (fun k=>T*|e k|≤u∨v≤T*|e k|) T k l-
      hybridKernel e (fun k=>T*|e k|≤u) (fun k=>v≤T*|e k|) k l‖≤max (2*u) (2/(c*v)) := by
  let P:L→Prop:=fun k=>T*|e k|≤u
  let Q:L→Prop:=fun k=>v≤T*|e k|
  have hn:0≤max (2*u) (2/(c*v)):=by positivity
  change ‖(if (P k∨Q k)∧(P l∨Q l) then avg (phase (e k-e l)) T else 0)-
      (if (P k∧P l)∨(Q k∧Q l∧e k=e l) then 1 else 0)‖≤_
  by_cases hret:(P k∨Q k)∧(P l∨Q l)
  · rw [if_pos hret]
    by_cases hslow:P k∧P l
    · rw [if_pos (Or.inl hslow)]
      calc
        _≤T*|e k-e l|:=norm_filter_slow _ _ hT
        _≤T*(|e k|+|e l|):=mul_le_mul_of_nonneg_left (abs_sub _ _) hT.le
        _≤2*u:=by
          have hk:=hslow.1
          have hl:=hslow.2
          dsimp [P] at hk hl
          rw [mul_add]
          linarith
        _≤_:=le_max_left _ _
    · by_cases he:e k=e l
      · have hk:Q k:=by
          rcases hret.1 with hk|hk
          · have hl:P l:=by simpa [P,he] using hk
            exact False.elim (hslow ⟨hk,hl⟩)
          · exact hk
        have hl:Q l:=by simpa [Q,he] using hk
        rw [if_pos (Or.inr ⟨hk,hl,he⟩),sub_eq_zero.mpr he,filter_zero _ hT,sub_self,norm_zero]
        exact hn
      · have hf:Q k∨Q l:=by tauto
        have hnot:¬((P k∧P l)∨(Q k∧Q l∧e k=e l)):=by tauto
        rw [if_neg hnot,sub_zero]
        have hm:v≤T*max |e k| |e l|:=by
          rcases hf with h|h
          · exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hT.le)
          · exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le)
        have hd:c*v≤T*|e k-e l|:=calc
          _≤c*(T*max |e k| |e l|):=mul_le_mul_of_nonneg_left hm hc.le
          _=T*(c*max |e k| |e l|):=by ring
          _≤_:=mul_le_mul_of_nonneg_left (hgap k l he) hT.le
        exact (norm_filter_fast _ _ hT (sub_ne_zero.mpr he)).trans
          ((div_le_div_of_nonneg_left (by norm_num) (mul_pos hc hv) hd).trans (le_max_right _ _))
  · have hnot:¬((P k∧P l)∨(Q k∧Q l∧e k=e l)):=by tauto
    rw [if_neg hret,if_neg hnot,sub_zero,norm_zero]
    exact hn

theorem grouped_threshold_readout (B:Matrix X L ℂ) (p:L→ℝ) (e:L→ℝ) (T u v c:ℝ)
    (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c)
    (hp:∀ k,0≤p k) (hgram:Bᴴ*B=Matrix.diagonal (fun k=>(p k:ℂ))) (hs:∑ k,p k=1)
    (hgap:∀ k l,e k≠e l→c*max |e k| |e l|≤|e k-e l|):
    (∑ x,‖sandwichDiag B (kernel e (fun g=>avg (phase g) T)) x-
      sandwichDiag B (hybridKernel e (fun k=>T*|e k|≤u) (fun k=>v≤T*|e k|)) x‖)≤
      2*Real.sqrt (∑ k,if T*|e k|≤u∨v≤T*|e k| then 0 else p k)+
      (Fintype.card L:ℝ)*max (2*u) (2/(c*v)) := by
  let P:L→Prop:=fun k=>T*|e k|≤u∨v≤T*|e k|
  let F:=kernel e (fun g=>avg (phase g) T)
  let G:=maskedKernel e P T
  let H:=hybridKernel e (fun k=>T*|e k|≤u) (fun k=>v≤T*|e k|)
  have hb (k:L):∑ x,Complex.normSq (B x k)=p k:=by
    have hh:=wave_normSq_sum B p hgram (fun j=>if j=k then (1:ℂ) else 0)
    have he (x:X):wave B (fun j=>if j=k then (1:ℂ) else 0) x=B x k:=by
      unfold wave
      simp [mul_ite]
    simp_rw [he] at hh
    simpa [apply_ite,mul_ite] using hh
  have h1:=shell_window_l1 B p e T hT hp hgram hs P
  have h2:=readout_error_grouped B G H p (max (2*u) (2/(c*v))) (by positivity) hb hs
      (masked_hybrid_kernel_bound e T u v c hT hu hv hc hgap)
  change (∑ x,‖sandwichDiag B F x-sandwichDiag B H x‖)≤_
  calc
    _≤∑ x,(‖sandwichDiag B F x-sandwichDiag B G x‖+
      ‖sandwichDiag B G x-sandwichDiag B H x‖):=sum_le_sum fun x _=>norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

end Shell
#print axioms masked_hybrid_kernel_bound
#print axioms grouped_threshold_readout
#print axioms maskedWave_continuous
#print axioms maskedWave_expand
#print axioms maskedWindow_exact
#print axioms avg_difference_l1
#print axioms shell_window_l1
#print axioms wave_sub
#print axioms wave_normSq_sum
#print axioms normSq_difference
#print axioms l1_probability_difference
#print axioms remove_shell_l1
end FractalTimeGrouping
