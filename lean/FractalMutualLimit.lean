import FractalEnergyEntropy
import FractalCut

noncomputable section
open FractalDensitySpectrum FractalDensityMarginals FractalEnergyEntropy
open FractalCut FractalPhysical FractalIIDMoments FractalFourierCube FractalSignedLattice
open Finset Real Filter
open scoped Topology
namespace FractalMutualLimit
variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
def von (ρ : Matrix V V ℂ) : ℝ :=
  if h : ρ.IsHermitian then spectralEntropy ρ h else 0

lemma von_eq (ρ : Matrix V V ℂ) (h : ρ.IsHermitian) :
    von ρ = spectralEntropy ρ h := dite_eq_left h

def quantumMI (E : V → ℝ) (b : V → ℂ) (m n : ℕ) : ℝ :=
  let ρ := jointDensity (energy (K:=Fin m) E) (energy (K:=Fin n) E) (wordAmp b) (wordAmp b)
  von (leftReduction ρ) + von (rightReduction ρ) - von ρ

theorem cut_eq (E : V → ℝ) (b : V → ℂ) (hb : ∑ i, law b i = 1)
    (hn : ∀ i, law b i ≠ 0 → E i ≠ 0) (m n : ℕ) :
    quantumMI E b m n = H E b m + H E b n - H E b (m+n) := by
  have norm (k : ℕ) : ∑ u : Fin k → V, Complex.normSq (wordAmp b u) = 1 := by
    simp only [wordAmp,map_prod]
    change (∑ u : Fin k → V, ∏ i, law b (u i)) = 1
    rw [←Fintype.prod_sum (fun _ : Fin k => law b)]
    simp [hb]
  unfold quantumMI
  dsimp only
  rw [leftReduction_nozero _ _ _ _ (norm n) (word_zero E b hn),
    rightReduction_nozero _ _ _ _ (norm m) (word_zero E b hn)]
  unfold jointDensity
  rw [von_eq _ (density_hermitian _ _),von_eq _ (density_hermitian _ _),
    von_eq _ (density_hermitian _ _),dephase_entropy,dephase_entropy,dephase_entropy,cut_reindex]
  rfl

theorem scaled_block (h : ℕ → ℝ) (d : ℝ)
    (he : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |h n - d * log n| ≤ C)
    (a : ℕ → ℕ) (η : ℝ) (hη : 0 < η)
    (ha : Tendsto (fun k : ℕ => (a k : ℝ) / k) atTop (𝓝 η)) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |h (a k) - d * log k| ≤ C := by
  obtain ⟨C,hC⟩ := he
  have ht : Tendsto a atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    refine (ha.pos_mul_atTop hη tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨C + |d| * (|log η|+1),?_⟩
  filter_upwards [ht.eventually hC,ht.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0,(ha.log hη.ne').abs.eventually (gt_mem_nhds (lt_add_one _))]
    with k hc hka hk hl
  rw [log_div (by positivity) (by positivity)] at hl
  rw [show h (a k) - d * log k = (h (a k) - d * log (a k)) + d * (log (a k) - log k) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add hc (mul_le_mul_of_nonneg_left hl.le (abs_nonneg d))

theorem cut_scale (h : ℕ → ℝ) (d : ℝ)
    (he : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |h n - d * log n| ≤ C)
    (a b : ℕ → ℕ) (hab : ∀ k, a k + b k = k)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1)
    (ha : Tendsto (fun k : ℕ => (a k : ℝ) / k) atTop (𝓝 η)) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |h (a k)+h (b k)-h k - d*log k| ≤ C := by
  have hb : Tendsto (fun k : ℕ => (b k : ℝ) / k) atTop (𝓝 (1-η)) := by
    refine (ha.const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have e : (a k : ℝ) + b k = k := by exact_mod_cast hab k
    field_simp
    linarith
  obtain ⟨A,hA⟩ := scaled_block h d he a η hη ha
  obtain ⟨B,hB⟩ := scaled_block h d he b _ (sub_pos.mpr hη') hb
  obtain ⟨C,hC⟩ := he
  refine ⟨A+B+C,?_⟩
  filter_upwards [hA,hB,hC] with k ha' hb' hc'
  rw [abs_le] at *
  constructor <;> linarith

/-- Infinite-window quantum quantumMI information with a bounded remainder,
including actual left and right partial traces of the dephased product. -/
theorem infinite_mutual [Nonempty V] (E : V → ℝ) (b : V → ℂ)
    (hb : ∑ i, law b i = 1) (hn : ∀ i, law b i ≠ 0 → E i ≠ 0) :
    ∃ (r : ℕ) (v : V → Label r) (L : (Fin r → ℤ) →ₗ[ℤ] ℝ) (j : V),
      0 < law b j ∧ v j = 0 ∧ Function.Injective (decode L) ∧ Full (law b) v ∧
      (∀ i, law b i ≠ 0 → E i = E j * decode L (Multiplicative.ofAdd (v i))) ∧
      ∀ (a c : ℕ → ℕ), (∀ k, a k + c k = k) →
      ∀ η : ℝ, 0 < η → η < 1 →
      Tendsto (fun k : ℕ => (a k : ℝ) / k) atTop (𝓝 η) →
      ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |quantumMI E b (a k) (c k) - (r:ℝ)/2*log k| ≤ C := by
  obtain ⟨r,v,L,j,hj,hz,hl,hf,hv⟩ := log_basis (law b) E
    (fun _ => Complex.normSq_nonneg _) hb hn
  have hi := decode_injective L hl
  refine ⟨r,v,L,j,hj,hz,hi,hf,hv,?_⟩
  intro a c hac η hη hη' ha
  have hh := entropy_scale_iid E b hb v hf _ hi _ (hn j hj.ne') hv
  simpa only [cut_eq E b hb hn,hac] using
    (cut_scale (H E b) ((r:ℝ)/2) hh a c hac η hη hη' ha)

#print axioms cut_eq
#print axioms scaled_block
#print axioms cut_scale
#print axioms infinite_mutual
end FractalMutualLimit
