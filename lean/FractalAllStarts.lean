import FractalMarginal

/-! Uniform convergence over every initial word, by pigeonhole and an
exact coordinate-block overlap inequality, rather than enumeration. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace FractalAllStarts
open FractalHaar FractalHaarPhysical FractalBridge FractalSpectral FractalPhysicalLimit
open FractalRowLimit FractalMixtureLimit FractalEmpirical FractalMarginal FractalPerron
variable {V I J:Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]

theorem row_reindex (B:Matrix V V ℂ) (hB:B.IsHermitian) (e:I≃J) (x y:J→V) :
    row B hB (x∘e) (y∘e)=row B hB x y := by
  have he: (x∘e=y∘e)↔x=y := by
    constructor
    · intro h
      funext j
      have hh:=congrFun h (e.symm j)
      simpa [Function.comp_def] using hh
    · intro h; rw [h]
  unfold row
  simp only [he,Function.comp_apply]
  have hq:=e.prod_comp (fun j=>qEntry hB.eigenvalues (specBasis B hB) (x j) (y j))
  have hp (g:space hB.eigenvalues):=(e.prod_comp (fun j=>localReadout hB.eigenvalues (specBasis B hB) g (x j) (y j)))
  rw [hq]
  simp_rw [hp]

theorem prob_reindex (u:V→ℝ) (e:I≃J) (y:J→V) : prob u (y∘e)=prob u y := by
  unfold prob
  exact e.prod_comp (fun j=>u (y j))

theorem tv_reindex (B:Matrix V V ℂ) (hB:B.IsHermitian) (e:I≃J) (x:J→V) (u:V→ℝ) :
    totalVariation (row B hB (x∘e)) (prob u)=totalVariation (row B hB x) (prob u) := by
  unfold totalVariation
  rw [←(e.symm.arrowCongr (Equiv.refl V)).sum_comp (fun y:I→V=>
      |row B hB (x∘e) y-prob u y|)]
  apply congrArg (fun z:ℝ=>z/2)
  apply Finset.sum_congr rfl
  intro y hy
  have he:(e.symm.arrowCongr (Equiv.refl V)) y=y∘e := by
    funext i
    simp [Equiv.arrowCongr_apply]
  rw [he,row_reindex,prob_reindex]

theorem row_overlap_tv (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:I→V)
    (u:V→ℝ) (hu1:∑ v,u v=1) :
    jointOverlap (row B hB x) (prob u)=1-totalVariation (row B hB x) (prob u) :=
  overlap_eq_one_sub_tv _ _ (row_sum B hB x) (prob_sum_one u hu1)

theorem invisible_block_tv (B:Matrix V V ℂ) (hB:B.IsHermitian) (a:V)
    (ha:invisible B hB a) (z:J→V) (u:V→ℝ) (hu:∀ v,0≤u v) (hu1:∑ v,u v=1) :
    totalVariation (row B hB (fun _:I=>a)) (prob u)-u a^Fintype.card I≤
      totalVariation (row B hB (Sum.elim (fun _:I=>a) z)) (prob u) := by
  have h:=invisible_block_overlap (I:=I) B hB a ha z u hu hu1
  have hinst : @Pi.instFintype (I⊕J) (fun _=>V) (fun a b=>propDecidable (a=b))
      inferInstance (fun _=>inferInstance) =
      @Pi.instFintype (I⊕J) (fun _=>V) (@instDecidableEqSum I J
        (fun a b=>propDecidable (a=b)) (fun a b=>propDecidable (a=b)))
      inferInstance (fun _=>inferInstance) := Subsingleton.elim _ _
  rw [←hinst] at h
  rw [row_overlap_tv (I:=I⊕J) B hB _ u hu1, row_overlap_tv (I:=I) B hB _ u hu1] at h
  linarith only [h]

/-- Scalar tail bound which works for either visible-zero sector or
invisible-zero sector, and hence for every unobserved block. -/
def blockLower (B:Matrix V V ℂ) (hB:B.IsHermitian) (a:V) (u:V→ℝ) (m:ℕ) : ℝ :=
  if weight B hB a<1 then (1-weight B hB a^(m+1))^2-u a^(m+1)
  else totalVariation (row B hB (fun _:Fin (m+1)=>a)) (prob u)-u a^(m+1)

theorem blockLower_bound (B:Matrix V V ℂ) (hB:B.IsHermitian) (a:V) (z:J→V)
    (u:V→ℝ) (hu:∀ v,0≤u v) (hu1:∑ v,u v=1) (m:ℕ) :
    blockLower B hB a u m≤totalVariation (row B hB (Sum.elim (fun _:Fin (m+1)=>a) z)) (prob u) := by
  unfold blockLower
  split_ifs with hh
  · simpa using visible_block_tv (I:=Fin (m+1)) B hB a z u hu hu1
  · have hw:=le_antisymm (weight_le_one B hB a) (le_of_not_gt hh)
    simpa using invisible_block_tv (I:=Fin (m+1)) B hB a
      (invisible_of_weight_one B hB a hw) z u hu hu1

theorem blockLower_tendsto (G:SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hconn:∀ i j,Nonempty (G.Walk i j)) (a:V) :
    let B:Matrix V V ℂ:=1+G.adjMatrix ℂ
    let hB:=ordinary_base_hermitian G
    Tendsto (blockLower B hB a (fun _:V=>(Fintype.card V:ℝ)⁻¹)) atTop (𝓝 1) := by
  dsimp only
  let B:Matrix V V ℂ:=1+G.adjMatrix ℂ
  let hB:=ordinary_base_hermitian G
  let u:V→ℝ:=fun _=>(Fintype.card V:ℝ)⁻¹
  change Tendsto (blockLower B hB a u) atTop (𝓝 1)
  have hc : 1<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hup : Tendsto (fun m:ℕ=>u a^(m+1)) atTop (𝓝 0) := by
    have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤u a by dsimp [u]; positivity)
      (show u a<1 from inv_lt_one_of_one_lt₀ hc)
    exact ht.comp (tendsto_add_atTop_nat 1)
  by_cases hw:weight B hB a<1
  · have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (weight_nonneg B hB a) hw
    have ht':Tendsto (fun m:ℕ=>weight B hB a^(m+1)) atTop (𝓝 0) :=
      ht.comp (tendsto_add_atTop_nat 1)
    have hl:=(((tendsto_const_nhds:Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1)).sub ht').pow 2).sub hup
    have he:blockLower B hB a u=(fun m:ℕ=>(1-weight B hB a^(m+1))^2-u a^(m+1)):= by
      funext m; simp [blockLower,hw]
    rw [he]
    simpa using hl
  · have hr:=ordinary_repeated_tv G hconn a
    have ht:=hr.sub hup
    have he:blockLower B hB a u=(fun m:ℕ=>totalVariation (row B hB (fun _:Fin (m+1)=>a)) (prob u)-u a^(m+1)):= by
      funext m; simp [blockLower,hw]
    rw [he]
    simpa [B,hB,u] using ht

theorem frequent_letter [Nonempty V] {n k:ℕ} (x:Fin n→V)
    (hk:Fintype.card V*k≤n) : ∃ a:V,k≤Fintype.card {i // x i=a} := by
  by_contra! h
  have hs : n=∑ a:V,Fintype.card {i // x i=a} := by
    simp_rw [Fintype.card_subtype]
    simpa using (Finset.card_eq_sum_card_fiberwise (f:=x) (s:=univ) (t:=univ) (by simp))
  have hlt : (∑ a:V,Fintype.card {i // x i=a})<∑ _:V,k :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty (fun a _=>h a)
  simp at hlt
  omega

theorem block_reduce (B:Matrix V V ℂ) (hB:B.IsHermitian) {n m:ℕ} (x:Fin n→V)
    (a:V) (hm:Fintype.card {i // x i=a}=m+1)
    (u:V→ℝ) (hu:∀ v,0≤u v) (hu1:∑ v,u v=1) :
    blockLower B hB a u m≤totalVariation (row B hB x) (prob u) := by
  let T:={i // x i=a}
  let J:={i // ¬x i=a}
  let e₀:Fin (m+1)≃T:=(Fintype.equivOfCardEq (by simpa using hm.symm))
  let e:(Fin (m+1)⊕J)≃Fin n:=(e₀.sumCongr (Equiv.refl J)).trans (Equiv.sumCompl (fun i=>x i=a))
  let z:J→V:=fun j=>x j.1
  have he:x∘e=Sum.elim (fun _:Fin (m+1)=>a) z := by
    funext i
    cases i with
    | inl i => exact (e₀ i).2
    | inr j => rfl
  have h:=blockLower_bound B hB a z u hu hu1 m
  rw [←he,tv_reindex] at h
  exact h

/-- The physical long-time row is asymptotically singular from uniform,
uniformly across **all** possible initial words at each strong-power depth.
No assumption of repeated starts survives. -/
theorem ordinary_all_starts_uniform_tv (G:SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hconn:∀ i j,Nonempty (G.Walk i j)) :
    let B:Matrix V V ℂ:=1+G.adjMatrix ℂ
    let hB:=ordinary_base_hermitian G
    ∀ ε:ℝ,0<ε→∃ N:ℕ,∀ n:ℕ,N≤n→∀ x:Fin n→V,
      |totalVariation (row B hB x) (prob (fun _:V=>(Fintype.card V:ℝ)⁻¹))-1|<ε := by
  dsimp only
  let B:Matrix V V ℂ:=1+G.adjMatrix ℂ
  let hB:=ordinary_base_hermitian G
  let u:V→ℝ:=fun _=>(Fintype.card V:ℝ)⁻¹
  intro ε hε
  have hu:∀ v,0≤u v:=by intro v; dsimp [u]; positivity
  have hcard: (Fintype.card V:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hu1:∑ v,u v=1:=by simp [u,hcard]
  have htail (a:V) : ∃ k:ℕ,∀ m:ℕ,k≤m→1-ε<blockLower B hB a u m := by
    have ht:=Metric.tendsto_nhds.mp (blockLower_tendsto G hconn a) ε hε
    obtain ⟨k,hk⟩:=eventually_atTop.mp ht
    refine ⟨k,fun m hm=>?_⟩
    have hh:=hk m hm
    change dist (blockLower B hB a u m) 1<ε at hh
    rw [Real.dist_eq,abs_lt] at hh
    linarith [hh.1]
  choose k hk using htail
  let L:=univ.sup k
  refine ⟨Fintype.card V*(L+1),?_⟩
  intro n hn x
  obtain ⟨a,ha⟩:=frequent_letter x hn
  have hnz:Fintype.card {i // x i=a}≠0:=by omega
  obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero hnz
  have hL : k a≤L := Finset.le_sup (mem_univ a)
  have hkm:k a≤m:=by omega
  have hlo:1-ε<totalVariation (row B hB x) (prob u) :=
    (hk a m hkm).trans_le (block_reduce B hB x a hm u hu hu1)
  have hhi:totalVariation (row B hB x) (prob u)≤1:=
    (point_tv_row_bounds B hB x x u hu hu1).2
  change |totalVariation (row B hB x) (prob u)-1|<ε
  rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
  linarith

#print axioms row_reindex
#print axioms prob_reindex
#print axioms tv_reindex
#print axioms row_overlap_tv
#print axioms invisible_block_tv
#print axioms blockLower_bound
#print axioms blockLower_tendsto
#print axioms frequent_letter
#print axioms block_reduce
#print axioms ordinary_all_starts_uniform_tv
end FractalAllStarts
