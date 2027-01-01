import FractalTimeHamming
import FractalTimeAntiConcentration
noncomputable section
open Finset Classical Filter
open scoped BigOperators Topology
namespace FractalTimeCLT
variable {X K:Type*} [Fintype X] [Fintype K] [DecidableEq X]

/-- Disjoint coordinate blocks embedded in an arbitrary word, so unused
coordinates and the remainder of a Euclidean division do not matter. -/
theorem embedded_block_ball {I J:Type*} [Fintype I] [Fintype J]
    (e:I×J ↪ K) (p:(K→X)→ℝ) (hp:∀ y,0≤p y) (x:K→X)
    (r κ:ℝ) (hblock:∀ i:I,eventMass p (fun y=>∀ j:J,y (e (i,j))=x (e (i,j)))≤κ):
    ((Fintype.card I:ℝ)-r)*eventMass p (fun y=>mismatch x y≤r)≤
      (Fintype.card I:ℝ)*κ := by
  calc
    _≤∑ i:I,eventMass p (fun y=>∀ j:J,y (e (i,j))=x (e (i,j))):=by
      unfold eventMass
      rw [mul_sum,sum_comm]
      apply sum_le_sum
      intro y hy
      by_cases h:mismatch x y≤r
      · rw [if_pos h]
        have he:(∑ i:I,if (∀ j:J,y (e (i,j))=x (e (i,j))) then p y else 0)=
            p y*∑ i:I,if (∀ j:J,y (e (i,j))=x (e (i,j))) then 1 else 0:=by
          rw [mul_sum]
          apply sum_congr rfl
          intro i hi
          split_ifs <;> simp
        rw [he]
        have hb:(Fintype.card I:ℝ)-(∑ i:I,if (∀ j:J,y (e (i,j))=x (e (i,j))) then 1 else 0)≤mismatch x y:=by
          calc
            _≤∑ i:I,∑ j:J,if y (e (i,j))=x (e (i,j)) then (0:ℝ) else 1:=by
              have he:(Fintype.card I:ℝ)=∑ _i:I,(1:ℝ):=by simp
              rw [he,←sum_sub_distrib]
              apply sum_le_sum
              intro i hi
              by_cases hh:∀ j:J,y (e (i,j))=x (e (i,j))
              · simp [hh]
              · rw [if_neg hh, sub_zero]
                push_neg at hh
                obtain ⟨j,hj⟩:=hh
                have hs:(∑ j:J,if y (e (i,j))=x (e (i,j)) then (0:ℝ) else 1)≥
                  (if y (e (i,j))=x (e (i,j)) then 0 else 1):=
                    single_le_sum (f:=fun k:J=>if y (e (i,k))=x (e (i,k)) then (0:ℝ) else 1)
                      (fun k _=>by split_ifs <;> norm_num) (mem_univ j)
                simpa [hj] using hs
            _≤mismatch x y:=by
              rw [←Fintype.sum_prod_type (fun z:I×J=>if y (e z)=x (e z) then (0:ℝ) else 1)]
              unfold mismatch
              rw [←Finset.sum_map univ e (fun i=>if y i=x i then (0:ℝ) else 1)]
              exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>by split_ifs <;> norm_num)
        rw [mul_comm ((Fintype.card I:ℝ)-r)]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp y)
      · rw [if_neg h,mul_zero]
        exact sum_nonneg fun i _=>by split_ifs <;> simp [hp]
    _≤∑ _i:I,κ:=sum_le_sum fun i _=>hblock i
    _=_:=by simp

def blockEmbedding (n k:ℕ):Fin (n/k)×Fin k ↪ Fin n :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self n k))

theorem block_tail_bound (n k:ℕ) (hk:0<k) (hn:2*k≤n)
    (p:(Fin n→X)→ℝ) (hp:∀ y,0≤p y) (x:Fin n→X) (δ κ:ℝ)
    (hδ:δ≤1/(4*(k:ℝ))) (hκ:0≤κ)
    (hblock:∀ i:Fin (n/k),eventMass p (fun y=>∀ j:Fin k,y (blockEmbedding n k (i,j))=x (blockEmbedding n k (i,j)))≤κ):
    eventMass p (fun y=>mismatch x y≤(n:ℝ)*δ)≤2*κ := by
  have hclass : @Pi.instFintype (Fin n) (fun _=>X) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→X)) := Subsingleton.elim _ _
  have h:=embedded_block_ball (blockEmbedding n k) p hp x ((n:ℝ)*δ) κ (by
    intro i
    rw [hclass]
    convert hblock i using 1
    unfold eventMass
    apply sum_congr rfl
    intro y hy
    split_ifs <;> simp_all)
  rw [hclass] at h
  simp only [Fintype.card_fin] at h
  let m:ℝ:=n/k
  have hn1:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have hk1:0<(k:ℝ):=by exact_mod_cast hk
  have h1 : (n:ℝ) ≤ 2*(n/k:ℕ)*(k:ℝ) := by
    have hrem:=Nat.mod_lt n hk
    have hdiv:=Nat.div_add_mod n k
    have hmk:1≤n/k:=Nat.one_le_div_iff hk |>.2 (by omega)
    have hmul:k≤(n/k)*k:=by simpa using Nat.mul_le_mul_right k hmk
    have he:n≤2*(n/k)*k:=by
      rw [Nat.mul_assoc, two_mul]
      rw [Nat.mul_comm k (n/k)] at hdiv
      omega
    exact_mod_cast he
  have h2 : (n:ℝ)*δ≤(n/k:ℕ)/2:=by
    have h3:=mul_le_mul_of_nonneg_left hδ hn1.le
    have h4 : (n:ℝ)*(1/(4*(k:ℝ)))≤(n/k:ℕ)/2:=by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
      have h5:(n:ℝ)*(1/(4*(k:ℝ)))*2=(n:ℝ)/(2*(k:ℝ)):=by field_simp; ring
      rw [h5]
      exact (div_le_iff₀ (by positivity : 0<2*(k:ℝ))).2 (by nlinarith [h1])
    exact h3.trans h4
  have hm : 0<(n/k:ℕ):=Nat.div_pos (by omega) hk
  have hm' : 0<((n/k:ℕ):ℝ):=by exact_mod_cast hm
  have hmass:0≤eventMass p (fun y=>mismatch x y≤(n:ℝ)*δ):=by
    unfold eventMass
    exact sum_nonneg fun _ _=>by split_ifs <;> simp [hp]
  have hcoef:=mul_le_mul_of_nonneg_right (show ((n/k:ℕ):ℝ)/2≤((n/k:ℕ):ℝ)-(n:ℝ)*δ by linarith) hmass
  have hfin:=hcoef.trans h
  apply (le_of_mul_le_mul_left _ hm')
  nlinarith [hfin]

#print axioms embedded_block_ball
#print axioms block_tail_bound

/-- A dephased ensemble with uniformly collision-bounded block-match readouts
cannot carry mass in Hamming balls of relative radius tending to zero.
The block size is chosen *before* the large-word limit. -/
theorem dephased_ball_zero (p:(n:ℕ)→(Fin n→X)→ℝ)
    (hp:∀ n y,0≤p n y) (x:(n:ℕ)→Fin n→X) (δ κ:ℕ→ℝ)
    (hδ:Tendsto δ atTop (𝓝 0)) (hκ:Tendsto κ atTop (𝓝 0))
    (hκ0:∀ k,0≤κ k)
    (hblock:∀ n k,0<k→∀ i:Fin (n/k),
      eventMass (p n) (fun y=>∀ j:Fin k,y (blockEmbedding n k (i,j))=x n (blockEmbedding n k (i,j)))≤κ k):
    Tendsto (fun n=>eventMass (p n) (fun y=>mismatch (x n) y≤(n:ℝ)*δ n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hk:=Metric.tendsto_atTop.mp hκ (ε/4) (by positivity)
  obtain ⟨k0,hk0⟩:=hk
  let k:=k0+1
  have hkpos:0<k:=by unfold k; omega
  have hc:κ k<ε/4:=by
    have h:=hk0 k (by unfold k; omega)
    simpa [Real.dist_eq,abs_of_nonneg (hκ0 k)] using h
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hδ (1/(4*(k:ℝ))) (by positivity)
  refine ⟨max N (2*k),?_⟩
  intro n hn
  have hδn:δ n≤1/(4*(k:ℝ)):=by
    have h:=hN n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq,sub_zero] at h
    exact (le_abs_self _).trans h.le
  have h:=block_tail_bound n k hkpos ((le_max_right _ _).trans hn) (p n) (hp n) (x n)
    (δ n) (κ k) hδn (hκ0 k) (hblock n k hkpos)
  have hmass:0≤eventMass (p n) (fun y=>mismatch (x n) y≤(n:ℝ)*δ n):=by
    unfold eventMass
    exact sum_nonneg fun y _=>by split_ifs <;> simp [hp n]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hmass]
  linarith

/-- Total-variation limit when the coherent slow component localizes and
 the matching dephased component escapes, with any common fast component. -/
theorem mixture_tv_limit {A:ℕ→Type*} [∀ n,Fintype (A n)]
    (s d f:(n:ℕ)→A n→ℝ) (hs:∀ n x,0≤s n x) (hd:∀ n x,0≤d n x)
    (hm:∀ n,(∑ x,s n x)=(∑ x,d n x)) (P:(n:ℕ)→A n→Prop)
    (m:ℝ) (hmass:Tendsto (fun n=>∑ x,s n x) atTop (𝓝 m))
    (hslow:Tendsto (fun n=>eventMass (s n) (fun x=>¬P n x)) atTop (𝓝 0))
    (hdeph:Tendsto (fun n=>eventMass (d n) (P n)) atTop (𝓝 0)):
    Tendsto (fun n=>(∑ x,|(s n x+f n x)-(d n x+f n x)|)/2) atTop (𝓝 m) := by
  have hl: Tendsto (fun n=>(∑ x,s n x)-eventMass (s n) (fun x=>¬P n x)-eventMass (d n) (P n))
    atTop (𝓝 m):=by simpa using (hmass.sub hslow).sub hdeph
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hmass
  · intro n
    exact (mixture_tv_sandwich (s n) (d n) (f n) (hs n) (hd n) (hm n) (P n)).1
  · intro n
    exact (mixture_tv_sandwich (s n) (d n) (f n) (hs n) (hd n) (hm n) (P n)).2

#print axioms dephased_ball_zero
#print axioms mixture_tv_limit

open FractalEmpirical FractalIIDMoments in
theorem spectral_collision_ball_zero {V:Type*} [Fintype V] [DecidableEq V]
    (p E:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |E j|)) (he:∀ i,p i≠0→E i≠0)
    (d:(n:ℕ)→(Fin n→X)→ℝ) (hd:∀ n y,0≤d n y) (x:(n:ℕ)→Fin n→X)
    (δ:ℕ→ℝ) (hδ:Tendsto δ atTop (𝓝 0))
    (hblock:∀ n k,0<k→∀ i:Fin (n/k),
      eventMass (d n) (fun y=>∀ j:Fin k,y (blockEmbedding n k (i,j))=x n (blockEmbedding n k (i,j)))≤
      ∑ w:Fin k→V,∑ v:Fin k→V,if (∏ j,E (w j))=(∏ j,E (v j)) then prob p w*prob p v else 0):
    Tendsto (fun n=>eventMass (d n) (fun y=>mismatch (x n) y≤(n:ℝ)*δ n)) atTop (𝓝 0) := by
  apply dephased_ball_zero d hd x δ _ hδ (product_collision_zero p E hp hs hv he) _ hblock
  intro k
  apply sum_nonneg
  intro w hw
  apply sum_nonneg
  intro v hv
  split_ifs <;> simp [prob_nonneg p hp,mul_nonneg]

/-- The finite-window approximation may be added in total variation;
its vanishing L1 error is the only additional limit assumption. -/
theorem tv_error_transfer {A:ℕ→Type*} [∀ n,Fintype (A n)]
    (a b c d:(n:ℕ)→A n→ℝ) (m:ℝ)
    (hab:Tendsto (fun n=>∑ x,|a n x-b n x|) atTop (𝓝 0))
    (hcd:Tendsto (fun n=>∑ x,|c n x-d n x|) atTop (𝓝 0))
    (hbc:Tendsto (fun n=>(∑ x,|b n x-c n x|)/2) atTop (𝓝 m)):
    Tendsto (fun n=>(∑ x,|a n x-d n x|)/2) atTop (𝓝 m) := by
  have herr:Tendsto (fun n=>((∑ x,|a n x-b n x|)+(∑ x,|c n x-d n x|))/2) atTop (𝓝 0):=by
    simpa using (hab.add hcd).div_const (2:ℝ)
  have hlo:=hbc.sub herr
  have hhi:=hbc.add herr
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro n
    have h:(∑ x,|b n x-c n x|)≤
      (∑ x,|a n x-d n x|)+(∑ x,|a n x-b n x|)+(∑ x,|c n x-d n x|):=by
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_le_sum
      intro x hx
      have h1:=abs_add_le (b n x-a n x) (a n x-d n x)
      have h2:=abs_add_le (b n x-d n x) (d n x-c n x)
      rw [show b n x-a n x+(a n x-d n x)=b n x-d n x by ring,abs_sub_comm (b n x) (a n x)] at h1
      rw [show b n x-d n x+(d n x-c n x)=b n x-c n x by ring,abs_sub_comm (d n x) (c n x)] at h2
      linarith
    linarith
  · intro n
    have h:(∑ x,|a n x-d n x|)≤
      (∑ x,|b n x-c n x|)+(∑ x,|a n x-b n x|)+(∑ x,|c n x-d n x|):=by
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_le_sum
      intro x hx
      have h1:=abs_add_le (a n x-b n x) (b n x-c n x)
      have h2:=abs_add_le (a n x-c n x) (c n x-d n x)
      rw [show a n x-b n x+(b n x-c n x)=a n x-c n x by ring] at h1
      rw [show a n x-c n x+(c n x-d n x)=a n x-d n x by ring] at h2
      linarith
    linarith

#print axioms spectral_collision_ball_zero
#print axioms tv_error_transfer
end FractalTimeCLT
