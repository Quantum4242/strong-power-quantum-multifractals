import FractalLogBasis
import FractalCollisionEntropy
import FractalDensityMarginals

noncomputable section
open FractalDensitySpectrum FractalDensityMarginals FractalEntropyFinite
open FractalIIDMoments FractalInformationBounds FractalCollisionEntropy
open FractalSignedLattice FractalLatticeMoment FractalFourierCube FractalPhysical
open Finset Filter Real
open scoped Topology
namespace FractalEnergyEntropy
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

def law (b : V → ℂ) (i : V) := Complex.normSq (b i)
def H (E : V → ℝ) (b : V → ℂ) (n : ℕ) :=
  entropy (groupMass (label (energy (K:=Fin n) E)) (wordAmp b))

theorem actual_entropy (E : V → ℝ) (b : V → ℂ) (n : ℕ) :
    spectralEntropy (dephaseDensity (label (energy (K:=Fin n) E)) (wordAmp b))
      (density_hermitian _ _) = H E b n := dephase_entropy _ _

open Classical in
theorem label_bounds {K W : Type*} [Fintype K] [Fintype W] [DecidableEq W] [Nonempty W]
    (b : V → ℂ) (hb : ∑ i, law b i = 1) (a : V → Label r)
    (A : (K → V) → W) (g : W → Label r) (hg : Function.Injective g)
    (ha : ∀ u, g (A u) = ∑ i, a (u i)) :
    let q := groupMass A (wordAmp b)
    0 < collision q ∧ -log (collision q) ≤ entropy q ∧
    entropy q ≤ (r:ℝ)/2*log ((Fintype.card K:ℝ)+1) + collisionConstant (law b) a := by
  have hsum := (groupMass_sum A (wordAmp b)).trans (wordAmp_normalized (K:=K) b hb)
  refine ⟨collision_pos _ (groupMass_nonneg _ _) hsum,
    collision_entropy_lower _ (groupMass_nonneg _ _) hsum,?_⟩
  have h := iid_dephase_entropy_log_explicit b hb A (fun w => (g w).2) (fun w => (g w).1)
    hg (fun v => (a v).2)
    (by intro u k; simp [ha,Prod.snd_sum,Finset.sum_apply,intLabelSum])
  rw [dephase_entropy,ZMod.card] at h
  simpa only [collisionConstant,law,Nat.cast_ofNat,add_assoc] using! h

/-- Classes for zero-amplitude words may be changed without changing the density. -/
theorem entropy_bounds [Nonempty V] (E : V → ℝ) (b : V → ℂ) (hb : ∑ i, law b i = 1)
    (a : V → Label r) (f : Multiplicative (Label r) →* ℝ) (hf : Function.Injective f)
    (c : ℝ) (hc : c ≠ 0) (ha : ∀ i, law b i ≠ 0 → E i = c*f (Multiplicative.ofAdd (a i)))
    (n : ℕ) :
    0 < signedCollision (law b) a n ∧
    -log (signedCollision (law b) a n) ≤ H E b n ∧
    H E b n ≤ (r:ℝ)/2*log ((n:ℝ)+1) + collisionConstant (law b) a := by
  classical
  let L := univ.image (fun u : Fin n → V => labelSum a u)
  let W := {l : Label r // l ∈ L}
  let A : (Fin n → V) → W := fun u => ⟨labelSum a u,mem_image_of_mem _ (mem_univ u)⟩
  have : Nonempty W := ⟨A (fun _ => Classical.choice (inferInstance : Nonempty V))⟩
  have he (u v : Fin n → V) : A u = A v ↔ labelSum a u = labelSum a v := Subtype.ext_iff
  have hprod (u : Fin n → V) (hu : wordAmp b u ≠ 0) :
      energy E u = c^n * f (Multiplicative.ofAdd (labelSum a u)) := by
    rw [signed_product_word f a u,← show (∏ _ : Fin n,c) = c^n by simp,←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    exact ha _ (fun h => prod_ne_zero_iff.mp hu i hi (Complex.normSq_eq_zero.mp h))
  have hm : dephaseDensity (label (energy (K:=Fin n) E)) (wordAmp b) =
      dephaseDensity A (wordAmp b) := by
    ext u v
    unfold dephaseDensity
    by_cases hu : wordAmp b u = 0
    · simp [hu]
    by_cases hv : wordAmp b v = 0
    · simp [hv]
    simp only [label_eq,hprod u hu,hprod v hv,mul_right_inj' (pow_ne_zero _ hc),
      hf.eq_iff,Multiplicative.ofAdd.injective.eq_iff,he]
  have hH := entropy_congr hm (density_hermitian _ _) (density_hermitian _ _)
  rw [actual_entropy,dephase_entropy] at hH
  have bound := label_bounds b hb a A (fun w => w.val) Subtype.val_injective (fun _ => rfl)
  dsimp only at bound
  rw [Fintype.card_fin] at bound
  rw [iid_energy_collision_expansion A b] at bound
  simp_rw [he] at bound
  rw [hH]
  have hh : (∑ u : Fin n → V, ∑ v : Fin n → V, if labelSum a u = labelSum a v then
      FractalEmpirical.prob (law b) u * FractalEmpirical.prob (law b) v else 0) = signedCollision (law b) a n := by rfl
  rw [←hh]
  have hD : @Pi.instFintype (Fin n) (fun _ => V) (fun i j => Classical.propDecidable (i=j)) (Fin.fintype n) (fun _ => inferInstance) = (inferInstance : Fintype (Fin n → V)) := Subsingleton.elim _ _
  rw [hD] at bound
  exact bound

theorem entropy_scale_iid [Nonempty V] (E : V → ℝ) (b : V → ℂ) (hb : ∑ i, law b i = 1)
    (a : V → Label r) (hfull : Full (law b) a)
    (f : Multiplicative (Label r) →* ℝ) (hf : Function.Injective f)
    (c : ℝ) (hc : c ≠ 0) (ha : ∀ i, law b i ≠ 0 → E i = c*f (Multiplicative.ofAdd (a i))) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |H E b n - (r:ℝ)/2 * log n| ≤ C := by
  let d := 1 / (tau (law b) a * (2*√π)^r * √(covariance (law b) a).det) + 1
  have ht := local_limit (law b) a (fun _ => Complex.normSq_nonneg _) hb hfull
  refine ⟨max (log d) ((r:ℝ)/2*log 2 + collisionConstant (law b) a),?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds (show _ < d from
    lt_add_one _))] with n hn ht'
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  obtain ⟨hpos,hlo,hhi⟩ := entropy_bounds E b hb a f hf c hc ha n
  have hh := Real.log_le_log (mul_pos (pow_pos (sqrt_pos_of_pos hn0) _) hpos) ht'.le
  rw [Real.log_mul (by positivity) hpos.ne',Real.log_pow,Real.log_sqrt hn0.le] at hh
  have hu := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
    (by linarith : (n:ℝ)+1 ≤ 2*n)
  rw [Real.log_mul (by norm_num) hn0.ne'] at hu
  apply abs_le.mpr
  constructor
  · linarith only [hlo,hh,le_max_left (log d) ((r:ℝ)/2*log 2 + collisionConstant (law b) a)]
  · apply le_trans _ (le_max_right _ _)
    linarith only [hhi,mul_le_mul_of_nonneg_left hu (show 0 ≤ (r:ℝ) by positivity)]

#print axioms actual_entropy
#print axioms label_bounds
#print axioms entropy_bounds
#print axioms entropy_scale_iid
end FractalEnergyEntropy
