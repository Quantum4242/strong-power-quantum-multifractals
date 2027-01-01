import FractalEmpirical

/-! Empirical-type statistical tests. Uniform over all words because the
bounds are exact product-law expectations, not an enumeration. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalTest
open FractalEmpirical
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def near (u:V→ℝ) (ε:ℝ) : Set (K→V) :=
  {w | ∀ v, |empirical v w-u v|<ε}

theorem p_le_one (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1) (v:V) :
    p v≤1 := by
  rw [←hs]
  exact Finset.single_le_sum (fun i _=>hp i) (mem_univ v)

theorem mass_mono_set (p:V→ℝ) (hp:∀ v,0≤p v) (A B:Set (K→V))
    (h:A⊆B) : mass p A≤mass p B := by
  apply expect_mono p hp
  intro w
  by_cases hw:w∈A
  · simp [hw,h hw]
  · simp [hw]; split_ifs <;> norm_num

theorem mass_union_bound {I:Type*} [Fintype I] (p:V→ℝ) (hp:∀ v,0≤p v)
    (A:I→Set (K→V)) (B:Set (K→V)) (h:∀ w∈B,∃ i,w∈A i) :
    mass p B≤∑ i,mass p (A i) := by
  unfold mass
  rw [←expect_sum]
  apply expect_mono p hp
  intro w
  by_cases hw:w∈B
  · obtain ⟨i,hi⟩:=h w hw
    calc
      _=1:=by simp [hw]
      _≤∑ j:I,if w∈A j then (1:ℝ) else 0 := by
        have ht:=Finset.single_le_sum (f:=fun j:I=>if w∈A j then (1:ℝ) else 0)
          (fun _ _=>by split_ifs <;> norm_num) (mem_univ i)
        simpa only [if_pos hi] using ht
  · simp only [if_neg hw]
    exact Finset.sum_nonneg (fun _ _=>by split_ifs <;> norm_num)

theorem chebyshev_uniform_bound (p:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1) (v:V)
    (hn:Fintype.card K≠0) (ε:ℝ) (hε:0<ε) :
    mass (K:=K) p {w | ε≤|empirical v w-p v|} ≤
      1/((Fintype.card K:ℝ)*ε^2) := by
  apply (empirical_chebyshev p hp hs v hn ε hε).trans
  apply div_le_div_of_nonneg_right
  · nlinarith [p_le_one p hp hs v,hp v,sq_nonneg (p v)]
  · positivity

theorem target_exterior_bound (u:V→ℝ) (hu:∀ v,0≤u v) (hs:∑ v,u v=1)
    (hn:Fintype.card K≠0) (ε:ℝ) (hε:0<ε) :
    mass (K:=K) u (near u ε)ᶜ ≤ (Fintype.card V:ℝ)/((Fintype.card K:ℝ)*ε^2) := by
  have h := mass_union_bound u hu
      (fun v:V=>{w:K→V | ε≤|empirical v w-u v|}) (near u ε)ᶜ
      (by intro w hw; simpa [near,not_forall,not_lt] using hw)
  apply h.trans
  calc
    _≤∑ v:V,1/((Fintype.card K:ℝ)*ε^2) :=
      Finset.sum_le_sum (fun v _=>chebyshev_uniform_bound u hu hs v hn ε hε)
    _=_:=by simp [div_eq_mul_inv]

/-- A prior separated from the target in one marginal has at most the
Chebyshev fraction of words passing the entire target test. -/
theorem separated_inside_bound (p u:V→ℝ) (hp:∀ v,0≤p v) (hs:∑ v,p v=1)
    (hn:Fintype.card K≠0) (ε:ℝ) (hε:0<ε) (hsep:∃ v,2*ε≤|p v-u v|) :
    mass (K:=K) p (near u ε) ≤ 1/((Fintype.card K:ℝ)*ε^2) := by
  obtain ⟨v,hv⟩:=hsep
  apply (mass_mono_set p hp (near u ε) {w | ε≤|empirical v w-p v|} ?_).trans
    (chebyshev_uniform_bound p hp hs v hn ε hε)
  intro w hw
  have hw' : |empirical v w-u v|<ε := hw v
  change ε≤|empirical v w-p v|
  have htri : |p v-u v| ≤ |p v-empirical v w|+|empirical v w-u v| := abs_sub_le _ _ _
  rw [abs_sub_comm (p v) (empirical v w)] at htri
  linarith

#print axioms p_le_one
#print axioms mass_mono_set
#print axioms mass_union_bound
#print axioms chebyshev_uniform_bound
#print axioms target_exterior_bound
#print axioms separated_inside_bound
end FractalTest
