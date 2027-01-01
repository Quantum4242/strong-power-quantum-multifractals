import FractalTimeWordConcentration
import FractalTimeDephasedWord
import FractalTimeTVLimit
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Classical Filter
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem actual_dephased_ball_zero (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (hu:∑ i,Complex.normSq (U x i)=1) (E:V→ℝ)
    (hE0:∀ i,U x i≠0→E i≠0)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    {L:ℕ→Type*} [∀ n,Fintype (L n)]
    (P:(n:ℕ)→(Fin n→V)→L n→Prop)
    (hunique:∀ n w l l',P n w l→P n w l'→l=l')
    (henergy:∀ n w v l,P n w l→P n v l→(∏ i,E (w i))=(∏ i,E (v i)))
    (δ:ℕ→ℝ) (hδ:Tendsto δ atTop (𝓝 0)):
    Tendsto (fun n=>eventMass (dephasedWord U x (P n)) (fun y=>mismatch (fun _=>x) y≤(n:ℝ)*δ n)) atTop (𝓝 0) := by
  apply spectral_collision_ball_zero (fun i=>Complex.normSq (U x i)) E
    (fun _=>Complex.normSq_nonneg _) hu hv (fun i hi=>hE0 i (fun h=>hi (by simp [h])))
    (fun n=>dephasedWord U x (P n)) (fun n y=>sum_nonneg fun l _=>Complex.normSq_nonneg _) (fun n _=>x) δ hδ
  intro n k hk i
  let e:Fin k ↪ Fin n := ⟨fun j=>blockEmbedding n k (i,j),fun j j' h=>congrArg Prod.snd ((blockEmbedding n k).injective h)⟩
  have h:=actual_dephased_embedding_bound U hU x hu E hE0 (P n) (hunique n) (henergy n) e
  have hclass : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  have hkclass : @Pi.instFintype (Fin k) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin k→V)):=Subsingleton.elim _ _
  rw [hclass,hkclass] at h
  convert h using 1
  unfold eventMass
  apply sum_congr rfl
  intro y hy
  simp [e]

#print axioms actual_dephased_ball_zero
end FractalTimeGrouping
namespace FractalTimeGrouping
open FractalProduct FractalTimeCLT FractalEmpirical
variable {V K L:Type*} [Fintype V] [DecidableEq V] [Fintype K] [Fintype L]

theorem coherentWord_mass (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (P:(K→V)→Prop):
    ∑ y:K→V,Complex.normSq (coherentWord U x P y)=
      ∑ w:K→V,if P w then prob (fun i=>Complex.normSq (U x i)) w else 0 := by
  let W:Matrix (K→V) (K→V) ℂ:=tensor (K:=K) U
  have hW:Wᴴ*W=1:=tensor_isometry U hU
  have hg:Wᴴ*W=Matrix.diagonal (fun _ :K→V=>(1:ℂ)):=by rw [hW,Matrix.diagonal_one]
  let b:(K→V)→ℂ:=fun w=>if P w then ∏ i,conj (U x (w i)) else 0
  have h:=wave_normSq_sum W (fun _=>1) hg b
  have he (y:K→V):wave W b y=coherentWord U x P y:=by
    unfold wave coherentWord
    apply sum_congr rfl
    intro w hw
    unfold W b tensor
    by_cases hh:P w <;> simp [hh,prod_mul_distrib]
  simp_rw [he,one_mul] at h
  rw [h]
  apply sum_congr rfl
  intro w hw
  unfold b prob
  by_cases hh:P w <;> simp [hh,Complex.normSq_conj]

theorem dephasedWord_mass (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (P:(K→V)→Prop) (Q:(K→V)→L→Prop)
    (hQ:∀ w l,Q w l→P w) (hex:∀ w,P w→∃ l,Q w l)
    (huniq:∀ w l l',Q w l→Q w l'→l=l'):
    (∑ y:K→V,dephasedWord U x Q y)=
      ∑ y:K→V,Complex.normSq (coherentWord U x P y) := by
  unfold dephasedWord
  rw [sum_comm]
  simp_rw [coherentWord_mass U hU x]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  by_cases h:P w
  · obtain ⟨l,hl⟩:=hex w h
    rw [sum_eq_single l]
    · simp [h,hl]
    · intro l' hl' hne
      have hn:¬Q w l':=fun hh=>hne (huniq w l' l hh hl)
      simp [hn]
    · simp
  · rw [if_neg h]
    apply sum_eq_zero
    intro l hl
    have hn:¬Q w l:=fun hh=>h (hQ w l hh)
    simp [hn]

#print axioms coherentWord_mass
#print axioms dephasedWord_mass
end FractalTimeGrouping
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalIIDMoments
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem actual_word_spatial_tv (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (x:V)
    (hu:∑ i,Complex.normSq (U x i)=1) (E:V→ℝ)
    (hE0:∀ i,U x i≠0→E i≠0)
    (hv:0<variance (fun i=>Complex.normSq (U x i)) (fun j=>Real.log |E j|))
    {L:ℕ→Type*} [∀ n,Fintype (L n)]
    (P:(n:ℕ)→(Fin n→V)→Prop) (Q:(n:ℕ)→(Fin n→V)→L n→Prop)
    (hQ:∀ n w l,Q n w l→P n w)
    (hex:∀ n w,P n w→∃ l,Q n w l)
    (hunique:∀ n w l l',Q n w l→Q n w l'→l=l')
    (henergy:∀ n w v l,Q n w l→Q n v l→(∏ i,E (w i))=(∏ i,E (v i)))
    (fast:(n:ℕ)→(Fin n→V)→ℝ) (δ:ℕ→ℝ) (hδ:Tendsto δ atTop (𝓝 0))
    (m:ℝ)
    (hmass:Tendsto (fun n=>∑ w:Fin n→V,if P n w then prob (fun i=>Complex.normSq (U x i)) w else 0) atTop (𝓝 m))
    (hslow:Tendsto (fun n=>eventMass (fun y=>Complex.normSq (coherentWord U x (P n) y))
      (fun y=>¬mismatch (fun _=>x) y≤(n:ℝ)*δ n)) atTop (𝓝 0)):
    Tendsto (fun n=>(∑ y:Fin n→V,|(Complex.normSq (coherentWord U x (P n) y)+fast n y)-
      (dephasedWord U x (Q n) y+fast n y)|)/2) atTop (𝓝 m) := by
  have hdeph:=actual_dephased_ball_zero U hU x hu E hE0 hv Q hunique henergy δ hδ
  apply mixture_tv_limit (fun n y=>Complex.normSq (coherentWord U x (P n) y))
    (fun n=>dephasedWord U x (Q n)) fast (fun _ _=>Complex.normSq_nonneg _)
    (fun n y=>sum_nonneg fun l _=>Complex.normSq_nonneg _) _
    (fun n y=>mismatch (fun _=>x) y≤(n:ℝ)*δ n) m _ hslow hdeph
  · intro n
    have h:=dephasedWord_mass U hU x (P n) (Q n) (hQ n) (hex n) (hunique n)
    have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
    rw [hf] at h
    exact h.symm
  · apply hmass.congr
    intro n
    have h:=coherentWord_mass U hU x (P n)
    have hf : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
    rw [hf] at h
    exact h.symm

#print axioms actual_word_spatial_tv
end FractalTimeGrouping
