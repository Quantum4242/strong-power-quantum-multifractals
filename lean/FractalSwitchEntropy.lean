import FractalPairMass
import FractalPairEntropy
import FractalRenyiHigh
import FractalShannon

/-! The actual matching-perturbed Cesàro rows preserve all positive
Rényi, Shannon and min-entropy dimensions of the unperturbed graph.
The finite error is uniform in the whole initial word and in the matching. -/
noncomputable section
open Classical Finset Filter FractalPairEntropy FractalEntropyFinite FractalRowLimit
open scoped Topology
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
namespace FractalSwitch

variable {K : Type*} [Fintype K]
def matchingEquiv (d : K → Bool) : (K→Fin 4) ≃ (K→Fin 4) :=
  ⟨moveWord d,moveWord d,move_inv d,move_inv d⟩

theorem actual_pairlaw (d : K→Bool) (j : K) (x : K→Fin 4) :
    pairlaw (matchingEquiv d) (P x) = pairlaw (matchingEquiv d) (Q d x) := by
  funext y
  exact (pair_mass d j x y).symm

theorem P_nonneg' (x y : K→Fin 4) : 0≤P x y := row_nonneg base base_herm x y
theorem P_sum (x : K→Fin 4) : ∑ y,P x y=1 := row_sum base base_herm x

theorem Q_sum (d : K→Bool) (j:K) (x : K→Fin 4) : ∑ y,Q d x y=1 := by
  let e := matchingEquiv d
  have h := congrArg (fun f : (K→Fin 4)→ℝ => ∑ y,f y) (actual_pairlaw d j x)
  change (∑ y, (P x y+P x (e y))) = ∑ y,(Q d x y+Q d x (e y)) at h
  rw [sum_add_distrib,sum_add_distrib,e.sum_comp (P x),e.sum_comp (Q d x),P_sum] at h
  linarith

theorem actual_shannon_error (d : K→Bool) (j:K) (x : K→Fin 4) :
    |entropy (P x)-entropy (Q d x)|≤Real.log 2 :=
  shannon_error (matchingEquiv d) (P x) (Q d x) (P_nonneg' x) (Q_nonneg d x)
    (actual_pairlaw d j x) (P_sum x) (Q_sum d j x)

theorem actual_renyi_error (d : K→Bool) (j:K) (x : K→Fin 4) (α : ℝ) (hα : 0<α) (hn : α≠1) :
    |renyi (P x) α-renyi (Q d x) α|≤Real.log 2 :=
  renyi_error (matchingEquiv d) (P x) (Q d x) (P_nonneg' x) (Q_nonneg d x)
    (actual_pairlaw d j x) (P_sum x) (Q_sum d j x) α hα hn

theorem actual_min_entropy_error (d : K→Bool) (j:K) (x : K→Fin 4) :
    |minEntropy (P x)-minEntropy (Q d x)|≤Real.log 2 :=
  min_entropy_error (matchingEquiv d) (P x) (Q d x) (P_nonneg' x) (Q_nonneg d x)
    (actual_pairlaw d j x) (P_sum x) (Q_sum d j x)

def density (n : ℕ) (h : ℝ) := h/((n:ℝ)*Real.log 4)

lemma density_error {n : ℕ} (hn : 0<n) {p q : ℝ} (h : |p-q|≤Real.log 2) :
    |density n p-density n q|≤1/(2*(n:ℝ)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  unfold density
  rw [←sub_div,abs_div,abs_of_pos (mul_pos hn' (Real.log_pos (by norm_num))),hlog4]
  have hden : 0<(n:ℝ)*(2*Real.log 2) := by positivity
  apply (div_le_iff₀ hden).2
  calc
    _≤Real.log 2:=h
    _=_:=by field_simp

theorem rate_difference_zero (p q : ℕ→ℝ) (h : ∀ n, 0<n → |p n-q n|≤Real.log 2) :
    Tendsto (fun n=>density n (p n)-density n (q n)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g:=fun n:ℕ => (1/2:ℝ)/(n:ℝ)) (Eventually.of_forall fun _=>norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sub_zero,Real.norm_eq_abs]
    convert density_error hn (h n hn) using 1 <;> ring
  · exact (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)) (a:=(1/2:ℝ)))

theorem transfer_limit (p q : ℕ→ℝ) (h : ∀ n, 0<n → |p n-q n|≤Real.log 2)
    (c : ℝ) (hp : Tendsto (fun n=>density n (p n)) atTop (𝓝 c)) :
    Tendsto (fun n=>density n (q n)) atTop (𝓝 c) := by
  have hz := rate_difference_zero p q h
  simpa [sub_sub_cancel] using hp.sub hz

def wordFintype (n : ℕ) : Fintype (Word n) :=
  @Pi.instFintype (Fin n) (fun _=>Fin 4) (instDecidableEqFin n) (Fin.fintype n) (fun _=>Fin.fintype 4)

def wordEntropy (n : ℕ) (p : Word n→ℝ) := @entropy (Word n) (wordFintype n) p
def wordRenyi (n : ℕ) (p : Word n→ℝ) (α : ℝ) := @renyi (Word n) (wordFintype n) p α
def wordMinEntropy (n : ℕ) (p : Word n→ℝ) := @minEntropy (Word n) (wordFintype n) inferInstance p

lemma shannon_error_word (n : ℕ) (d : Fin n→Bool) (j : Fin n) (x : Word n) :
    |wordEntropy n (P x)-wordEntropy n (Q d x)|≤Real.log 2 := by
  have h:=actual_shannon_error (K:=Fin n) d j x
  have hh : (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4))=wordFintype n:=Subsingleton.elim _ _
  change |@entropy (Word n) (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4)) (P x)-@entropy (Word n) (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4)) (Q d x)|≤Real.log 2 at h
  rw [hh] at h
  exact h

lemma renyi_error_word (n : ℕ) (d : Fin n→Bool) (j : Fin n) (x : Word n) (α : ℝ) (hα : 0<α) (hn : α≠1) :
    |wordRenyi n (P x) α-wordRenyi n (Q d x) α|≤Real.log 2 := by
  have h:=actual_renyi_error (K:=Fin n) d j x α hα hn
  have hh : (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4))=wordFintype n:=Subsingleton.elim _ _
  change |@renyi (Word n) (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4)) (P x) α-@renyi (Word n) (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4)) (Q d x) α|≤Real.log 2 at h
  rw [hh] at h
  exact h

lemma min_entropy_error_word (n : ℕ) (d : Fin n→Bool) (j : Fin n) (x : Word n) :
    |wordMinEntropy n (P x)-wordMinEntropy n (Q d x)|≤Real.log 2 := by
  have h:=actual_min_entropy_error (K:=Fin n) d j x
  have hh : (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4))=wordFintype n:=Subsingleton.elim _ _
  change |@minEntropy (Word n) (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4)) inferInstance (P x)-@minEntropy (Word n) (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4)) inferInstance (Q d x)|≤Real.log 2 at h
  rw [hh] at h
  exact h

theorem shannon_transfer (d : (n:ℕ)→Fin n→Bool) (x : (n:ℕ)→Word n)
    (c : ℝ) (h : Tendsto (fun n=>density n (wordEntropy n (P (x n)))) atTop (𝓝 c)) :
    Tendsto (fun n=>density n (wordEntropy n (Q (d n) (x n)))) atTop (𝓝 c) := by
  exact transfer_limit (fun n=>wordEntropy n (P (x n))) (fun n=>wordEntropy n (Q (d n) (x n)))
    (fun n hn=>shannon_error_word n (d n) ⟨0,hn⟩ (x n)) c h

theorem renyi_transfer (d : (n:ℕ)→Fin n→Bool) (x : (n:ℕ)→Word n)
    (α : ℝ) (hα : 0<α) (hn : α≠1)
    (c : ℝ) (h : Tendsto (fun n=>density n (wordRenyi n (P (x n)) α)) atTop (𝓝 c)) :
    Tendsto (fun n=>density n (wordRenyi n (Q (d n) (x n)) α)) atTop (𝓝 c) := by
  exact transfer_limit (fun n=>wordRenyi n (P (x n)) α) (fun n=>wordRenyi n (Q (d n) (x n)) α)
    (fun n hn' => renyi_error_word n (d n) ⟨0,hn'⟩ (x n) α hα hn) c h

theorem min_entropy_transfer (d : (n:ℕ)→Fin n→Bool) (x : (n:ℕ)→Word n)
    (c : ℝ) (h : Tendsto (fun n=>density n (wordMinEntropy n (P (x n)))) atTop (𝓝 c)) :
    Tendsto (fun n=>density n (wordMinEntropy n (Q (d n) (x n)))) atTop (𝓝 c) := by
  exact transfer_limit (fun n=>wordMinEntropy n (P (x n))) (fun n=>wordMinEntropy n (Q (d n) (x n)))
    (fun n hn=>min_entropy_error_word n (d n) ⟨0,hn⟩ (x n)) c h

#print axioms density_error
#print axioms rate_difference_zero
#print axioms transfer_limit
#print axioms shannon_error_word
#print axioms renyi_error_word
#print axioms min_entropy_error_word
#print axioms Q_sum
#print axioms actual_shannon_error
#print axioms actual_renyi_error
#print axioms actual_min_entropy_error
#print axioms shannon_transfer
#print axioms renyi_transfer
#print axioms min_entropy_transfer
end FractalSwitch
