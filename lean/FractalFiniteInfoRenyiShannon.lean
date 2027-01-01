import FractalFiniteInfoRenyiBounds
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Finset
open scoped ComplexOrder Matrix ComplexConjugate BigOperators
namespace FractalFiniteInfoEntropy
open FractalDensitySpectrum FractalEntropyFinite FractalPairEntropy FractalPurity FractalCesaro
variable {S R I J:Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype R] [DecidableEq R] [Nonempty R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def pureEntropy (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ) :=
    spectralEntropy (reduced E F a b t) (reduced_hermitian E F a b t)

lemma pureEntropy_swap (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ):
    pureEntropy E F a b t=pureEntropy F E b a t:=by
  let B:=coeffMat E F a b t
  have hL:pureEntropy E F a b t=rootEntropy (B*Bᴴ).charpoly:=
    (rootEntropy_charpoly _ (Matrix.isHermitian_mul_conjTranspose_self B)).symm
  have hR:pureEntropy F E b a t=rootEntropy (Bᴴ*B).charpoly:=by
    unfold pureEntropy
    rw [←rootEntropy_charpoly,reduced_swap,Matrix.charpoly_transpose]
  have hG:rootEntropy (B*Bᴴ).charpoly=rootEntropy (Bᴴ*B).charpoly:=by
    rw [rootEntropy_charpoly _ (Matrix.isHermitian_mul_conjTranspose_self B),
      rootEntropy_charpoly _ (Matrix.isHermitian_conjTranspose_mul_self B)]
    exact gram_entropy B
  exact hL.trans (hG.trans hR.symm)

theorem pureEntropy_right (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (g:R→J) (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hr:∀ r,0<partMass b g r):
    let avg:=∑ r,partMass b g r*pureEntropy E F a (partAmp b g r) t
    avg≤pureEntropy E F a b t ∧ pureEntropy E F a b t≤entropy (partMass b g)+avg:=by
  dsimp only
  let A:=fun r=>reduced E F a (partAmp b g r) t
  let hA:∀ r,(A r).PosSemidef:=fun r=>Matrix.posSemidef_self_mul_conjTranspose _
  let hm:(∑ r,(partMass b g r:ℂ) • A r).IsHermitian:=by
    rw [←pureRightMixture E F a b t g ha hr]
    exact reduced_hermitian E F a b t
  have he:spectralEntropy _ hm=pureEntropy E F a b t:=by
    unfold pureEntropy
    rw [←rootEntropy_charpoly,←rootEntropy_charpoly,←pureRightMixture E F a b t g ha hr]
  have hL:=ensemble_entropy_lower A hA (partMass b g) (fun r=>(hr r).le) ((partMass_sum b g).trans hb) hm
  have ht (r:J):(A r).trace=1:=by
    unfold A Matrix.trace Matrix.diag
    simp_rw [reduced_diagonal E F a (partAmp b g r) t (partAmp_norm _ _ _ (hr r))]
    rw [←Complex.ofReal_sum,ha,Complex.ofReal_one]
  have hU:=ensemble_entropy_upper A (fun r=>(hA r).isHermitian) (partMass b g)
    (fun r=>(hr r).le) (fun r=>(hA r).eigenvalues_nonneg) ht hm
  rw [he] at hL hU
  exact ⟨hL,hU⟩

theorem pureEntropy_rectangles (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) (t:ℝ)
    (f:S→I) (g:R→J) (ha:∑ i,Complex.normSq (a i)=1) (hb:∑ j,Complex.normSq (b j)=1)
    (hf:∀ i,0<partMass a f i) (hg:∀ j,0<partMass b g j):
    let avg:=∑ j,∑ i,partMass a f i*partMass b g j*pureEntropy E F (partAmp a f i) (partAmp b g j) t
    avg≤pureEntropy E F a b t ∧
      pureEntropy E F a b t≤entropy (partMass a f)+entropy (partMass b g)+avg:=by
  dsimp only
  have h₁:=pureEntropy_right E F a b t g ha hb hg
  have h₂ (j:J):=(pureEntropy_right F E (partAmp b g j) a t f (partAmp_norm _ _ _ (hg j)) ha hf)
  dsimp only at h₁ h₂
  have hh (j:J): (∑ i,partMass a f i*pureEntropy E F (partAmp a f i) (partAmp b g j) t) ≤
    pureEntropy E F a (partAmp b g j) t ∧ pureEntropy E F a (partAmp b g j) t ≤
       entropy (partMass a f)+∑ i,partMass a f i*pureEntropy E F (partAmp a f i) (partAmp b g j) t:=by
    simpa only [pureEntropy_swap F E] using h₂ j
  have hL: (∑ j,partMass b g j*(∑ i,partMass a f i*pureEntropy E F (partAmp a f i) (partAmp b g j) t)) ≤
      ∑ j,partMass b g j*pureEntropy E F a (partAmp b g j) t:=
    sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hh j).1 (hg j).le
  have hU: (∑ j,partMass b g j*pureEntropy E F a (partAmp b g j) t)≤
      ∑ j,partMass b g j*(entropy (partMass a f)+∑ i,partMass a f i*pureEntropy E F (partAmp a f i) (partAmp b g j) t):=
    sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hh j).2 (hg j).le
  have he: ∑ j,partMass b g j*(∑ i,partMass a f i*pureEntropy E F (partAmp a f i) (partAmp b g j) t)=
      ∑ j,∑ i,partMass a f i*partMass b g j*pureEntropy E F (partAmp a f i) (partAmp b g j) t:=by
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  rw [he] at hL
  simp_rw [mul_add] at hU
  rw [sum_add_distrib,←sum_mul,partMass_sum,hb,one_mul,he] at hU
  exact ⟨hL.trans h₁.1, by linarith [h₁.2]⟩
#print axioms pureEntropy_swap
#print axioms pureEntropy_rectangles
end FractalFiniteInfoEntropy
