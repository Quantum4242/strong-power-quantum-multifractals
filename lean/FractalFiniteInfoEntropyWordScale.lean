import FractalFiniteInfoEntropyWordGrouping

noncomputable section
open Classical Finset Set MeasureTheory Filter
open scoped BigOperators Topology
namespace FractalFiniteInfoEntropy
open FractalFiniteInfo FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEntropyFinite
open FractalSignedLattice FractalFourierCube FractalEnergyEntropy FractalCollisionEntropy FractalIIDMoments
open FractalLatticeMoment FractalInformationBounds FractalEmpirical
set_option backward.isDefEq.respectTransparency false
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] {r:ℕ}

lemma wordLevel_collision (E:V→ℝ) (b:V→ℂ) (a:V→Label r)
    (f:Multiplicative (Label r)→*ℝ) (hf:Function.Injective f) (c:ℝ) (hc:c≠0)
    (he:∀ i,law b i≠0 → E i=c*f (Multiplicative.ofAdd (a i))) (n:ℕ) :
    ∑ i,Complex.normSq (wordLevelAmp E b n i)^2=signedCollision (law b) a n := by
  simp_rw [wordLevelAmp,groupedAmp_mass]
  change collision (groupMass (label (energy (K:=Fin n) E)) (wordAmp b))=_
  rw [group_collision_expansion]
  simp_rw [wordAmp_normSq]
  unfold signedCollision
  have hprod (u:Fin n→V) (hu:prob (law b) u≠0) :
      energy E u=c^n*f (Multiplicative.ofAdd (labelSum a u)):=by
    rw [signed_product_word f a u,←show (∏ _ : Fin n,c)=c^n by simp,←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    exact he _ (Finset.prod_ne_zero_iff.mp hu i hi)
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  change (if label (energy E) u=label (energy E) v then prob (law b) u*prob (law b) v else 0)=
    if labelSum a u=labelSum a v then prob (law b) u*prob (law b) v else 0
  by_cases hu:prob (law b) u=0
  · simp [hu]
  by_cases hv:prob (law b) v=0
  · simp [hv]
  simp only [label_eq,hprod u hu,hprod v hv,mul_right_inj' (pow_ne_zero _ hc),hf.eq_iff,Multiplicative.ofAdd.injective.eq_iff]

/-- Two explicit uniform log-scale bounds needed for arbitrary entropy
truncations, derived from the actual certified lattice local limit and
entropy scaling. -/
theorem wordLevel_scale (E:V→ℝ) (b:V→ℂ) (hb:∑ i,law b i=1)
    (a:V→Label r) (hfull:Full (law b) a)
    (f:Multiplicative (Label r)→*ℝ) (hf:Function.Injective f) (c:ℝ) (hc:c≠0)
    (he:∀ i,law b i≠0 → E i=c*f (Multiplicative.ofAdd (a i))) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ n in atTop,
      (∑ i,Complex.normSq (wordLevelAmp E b n i)^2≤Real.exp (C-(r:ℝ)/2*Real.log n)) ∧
      entropy (fun i=>Complex.normSq (wordLevelAmp E b n i))≤(r:ℝ)/2*Real.log n+C := by
  let c1:=1/(tau (law b) a * (2*Real.sqrt Real.pi)^r * Real.sqrt (covariance (law b) a).det)+1
  have ht:=local_limit (law b) a (fun _=>Complex.normSq_nonneg _) hb hfull
  obtain ⟨C,hC⟩:=entropy_scale_iid E b hb a hfull f hf c hc he
  refine ⟨max 0 (max C (Real.log c1)),le_max_left _ _,?_⟩
  filter_upwards [hC,eventually_ge_atTop 1,ht.eventually (gt_mem_nhds (show _ < c1 from lt_add_one _))]
    with n hn hn1 hncol
  rw [wordLevel_entropy,wordLevel_collision E b a f hf c hc he n]
  constructor
  · obtain ⟨hpos,_,_⟩:=entropy_bounds E b hb a f hf c hc he n
    have hn0:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
    have hp:0<Real.sqrt (n:ℝ)^r*signedCollision (law b) a n:=mul_pos (pow_pos (Real.sqrt_pos.2 hn0) _) hpos
    have hh:=Real.log_le_log hp hncol.le
    rw [Real.log_mul (pow_ne_zero _ (Real.sqrt_pos.2 hn0).ne') hpos.ne',
      Real.log_pow,Real.log_sqrt hn0.le] at hh
    have hh':Real.log (signedCollision (law b) a n)≤max 0 (max C (Real.log c1))-(r:ℝ)/2*Real.log n:=by
      have hc1:Real.log c1≤max 0 (max C (Real.log c1)):=(le_max_right _ _).trans (le_max_right _ _)
      linarith
    exact (Real.log_le_iff_le_exp hpos).mp hh'
  · have hc' : C≤max 0 (max C (Real.log c1)):=(le_max_left _ _).trans (le_max_right _ _)
    have hh:= (abs_le.mp hn).2
    linarith

#print axioms wordLevel_collision
#print axioms wordLevel_scale
end FractalFiniteInfoEntropy
