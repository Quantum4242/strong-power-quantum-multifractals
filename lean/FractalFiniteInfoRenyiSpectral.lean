import FractalFiniteInfoRenyiLatticeBound
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
open FractalEntropyFinite FractalPairEntropy FractalLatticeEntropy FractalInformationBounds
variable {W A:Type*} [Fintype W] [Nonempty W] [Fintype A] [Nonempty A] {r:ℕ}

/-- Explicit logarithmic bound for a fixed finite torsion/lattice
spectral distribution, using a uniform exponential moment on the
natural square-root lattice scale. -/
theorem grouped_renyi_log_scale (p:W→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (z:W→Fin r→ℤ) (s:W→A) (hz:Function.Injective (fun i=>(s i,z i)))
    (c:Fin r→ℤ) (n:ℕ) (α M:ℝ) (hα:0<α) (hα1:α<1) (hM:0<M)
    (hm:∑ i,p i*Real.exp (latticeCost z c (Real.sqrt (n+1)) i)≤M):
    renyi p α≤(r:ℝ)/2*Real.log (n+1)+Real.log (Fintype.card A:ℝ)+
      r*Real.log (1+2*(1-α)/α)+α/(1-α)*Real.log M := by
  let β:=α/(1-α)
  let N:ℝ:=n+1
  let L:=Real.sqrt N
  have hβ:0<β:=div_pos hα (sub_pos.mpr hα1)
  have hN:1≤N:=by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hNp:0<N:=by linarith
  have hL:0<L:=Real.sqrt_pos.2 hNp
  have hL1:1≤L:=by simpa [L] using Real.sqrt_le_sqrt hN
  have hc:(fun i=>β*latticeCost z c L i)=latticeCost z c (L/β):=by
    funext i; unfold latticeCost
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    field_simp [hL.ne',hβ.ne']
  have hpart:=finite_torsion_partition (L/β) (div_pos hL hβ) z s hz c
  have hh:=Real.log_le_log (partition_pos (latticeCost z c (L/β))) hpart
  have hcard:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
  rw [Real.log_mul hcard.ne' (pow_ne_zero _ (by positivity : (1+2*(L/β):ℝ)≠0)),Real.log_pow] at hh
  have hlog:Real.log (1+2*(L/β))≤Real.log (1+2/β)+Real.log N/2:=by
    calc
      _≤Real.log ((1+2/β)*L):=Real.log_le_log (by positivity) (by rw [show (1+2/β)*L=L+2*(L/β) by ring]; linarith)
      _=_:=by rw [Real.log_mul (by positivity) hL.ne',show Real.log L=Real.log N/2 from Real.log_sqrt hNp.le]
  have hlogM:Real.log (∑ i,p i*Real.exp (latticeCost z c L i))≤Real.log M:=by
    apply Real.log_le_log _ hm
    obtain ⟨i,hi⟩:∃ i,0<p i:=by
      by_contra! h
      have he:∀ i,p i=0:=fun i=>le_antisymm (h i) (hp i)
      simp [he] at hs
    exact (mul_pos hi (Real.exp_pos _)).trans_le (single_le_sum (fun j _=>mul_nonneg (hp j) (Real.exp_pos _).le) (mem_univ i))
  have hs:=renyi_exponential_cost p (latticeCost z c L) hp hs α hα hα1
  change renyi p α≤Real.log (partition (fun i=>β*latticeCost z c L i))+β*Real.log (∑ i,p i*Real.exp (latticeCost z c L i)) at hs
  rw [hc] at hs
  have hβeq:2/β=2*(1-α)/α:=by unfold β; field_simp [hα.ne', (sub_pos.mpr hα1).ne']
  rw [←hβeq]
  change renyi p α≤(r:ℝ)/2*Real.log N+Real.log (Fintype.card A:ℝ)+r*Real.log (1+2/β)+β*Real.log M
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r),mul_le_mul_of_nonneg_left hlogM hβ.le]
#print axioms grouped_renyi_log_scale
end FractalFiniteInfoEntropy
