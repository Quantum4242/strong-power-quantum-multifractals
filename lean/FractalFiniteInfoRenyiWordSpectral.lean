import FractalFiniteInfoRenyiIIDSpectral
import FractalFiniteInfoRenyiBounds
import FractalFiniteInfoEntropyDepthScale
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalDensityMarginals FractalPhysical FractalEnergyEntropy FractalEntropyFinite FractalSignedLattice FractalIIDMoments FractalLatticeMoment FractalPairEntropy
variable {V:Type*} [Fintype V] [DecidableEq V] [Nonempty V] {r:ℕ}

lemma dephase_moment {S L:Type*} [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    (f:S→L) (a:S→ℂ) (α:ℝ) (hα:0<α):
    rootMoment (dephaseDensity f a).charpoly α = moment (groupMass f a) α:=by
  rw [←groupDensity,rootMoment_charpoly _ (Matrix.isHermitian_mul_conjTranspose_self _),
    gram_moment _ α hα,←rootMoment_charpoly,groupGram]
  unfold rootMoment moment
  rw [Matrix.charpoly_diagonal,Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun _ _=>Polynomial.X_sub_C_ne_zero _))]
  simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map]
  rfl

theorem wordLevel_renyi_bound (E:V→ℝ) (b:V→ℂ) (hb:∑ i,law b i=1)
    (a:V→Label r) (f:Multiplicative (Label r)→*ℝ) (hf:Function.Injective f) (c:ℝ) (hc:c≠0)
    (ha:∀ i,law b i≠0 → E i=c*f (Multiplicative.ofAdd (a i))) (α:ℝ) (hα:0<α) (hα1:α<1):
    ∃ C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,
      renyi (fun i=>Complex.normSq (wordLevelAmp E b n i)) α≤(r:ℝ)/2*Real.log ((n:ℝ)+1)+C:=by
  let B:=∑ i:V,∑ k:Fin r,|(a i).2 k-(mean (law b) (fun v=>((a v).2 k:ℝ)))|
  have hB:0≤B:=by positivity
  have hbound:∀ i k,|((a i).2 k:ℝ)-mean (law b) (fun v=>((a v).2 k:ℝ))|≤B:=by
    intro i k
    calc
      _≤∑ l:Fin r,|((a i).2 l:ℝ)-mean (law b) (fun v=>((a v).2 l:ℝ))|:=single_le_sum (fun j _=>abs_nonneg _) (mem_univ k)
      _≤B:=by
        unfold B
        exact single_le_sum (f:=fun j:V=>∑ l:Fin r,|((a j).2 l:ℝ)-mean (law b) (fun v=>((a v).2 l:ℝ))|) (fun j _=>sum_nonneg fun l _=>abs_nonneg _) (mem_univ i)
  let C:=Real.log 2+r*Real.log (1+2*(1-α)/α)+α/(1-α)*Real.log
    (2*((r:ℝ)+1)*Real.exp ((r:ℝ)+(r:ℝ)^2*B^2/2+(r:ℝ)^3*B^3))
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  have hsqrt:Tendsto (fun n:ℕ=>Real.sqrt ((n:ℝ)+1)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (by simpa [Function.comp_def,Nat.cast_add] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)))
  filter_upwards [hsqrt.eventually_ge_atTop ((r:ℝ)*B)] with n hn
  let L:=univ.image (fun u:Fin n→V=>labelSum a u)
  let W:={l:Label r // l∈L}
  let A:(Fin n→V)→W:=fun u=>⟨labelSum a u,mem_image_of_mem _ (mem_univ u)⟩
  letI:Nonempty W:=⟨A (fun _=>Classical.choice (inferInstance:Nonempty V))⟩
  have he (u v:Fin n→V):A u=A v↔labelSum a u=labelSum a v:=Subtype.ext_iff
  have hprod (u:Fin n→V) (hu:wordAmp b u≠0):energy E u=c^n*f (Multiplicative.ofAdd (labelSum a u)):=by
    rw [signed_product_word f a u,←show (∏ _:Fin n,c)=c^n by simp,←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    exact ha _ (fun h=>prod_ne_zero_iff.mp hu i hi (Complex.normSq_eq_zero.mp h))
  have hm:dephaseDensity (label (energy (K:=Fin n) E)) (wordAmp b)=dephaseDensity A (wordAmp b):=by
    ext u v
    unfold dephaseDensity
    by_cases hu:wordAmp b u=0
    · simp [hu]
    by_cases hv:wordAmp b v=0
    · simp [hv]
    simp only [label_eq,hprod u hu,hprod v hv,mul_right_inj' (pow_ne_zero _ hc),
      hf.eq_iff,Multiplicative.ofAdd.injective.eq_iff,he]
  have hM:moment (fun i=>Complex.normSq (wordLevelAmp E b n i)) α=moment (groupMass A (wordAmp b)) α:=by
    simp_rw [wordLevelAmp,groupedAmp_mass]
    rw [←dephase_moment _ _ α hα,hm,dephase_moment _ _ α hα]
  unfold renyi
  rw [hM]
  have h:=iid_grouped_renyi_log (K:=Fin n) b hb A (fun w=>w.val.2) (fun w=>w.val.1)
    (fun i j h=>Subtype.ext h) (fun v=>(a v).2)
    (by intro u k; simp [A,labelSum,intLabelSum,Prod.snd_sum,Finset.sum_apply])
    B α hB hα hα1 hbound (by simpa using hn)
  rw [Fintype.card_fin,ZMod.card] at h
  change Real.log (moment (groupMass A (wordAmp b)) α)/(1-α)≤_
  have h' : renyi (groupMass A (wordAmp b)) α≤(r:ℝ)/2*Real.log ((n:ℝ)+1)+C:=by
    have hD : @Pi.instFintype (Fin n) (fun _ => V) (fun i j => Classical.propDecidable (i=j)) (Fin.fintype n) (fun _ => inferInstance) = (inferInstance : Fintype (Fin n → V)) := Subsingleton.elim _ _
    rw [hD] at h
    norm_num at h
    simpa only [C,add_assoc] using h
  exact h'.trans (add_le_add_right (le_max_right 0 C) _)
#print axioms wordLevel_renyi_bound
end FractalFiniteInfoEntropy
