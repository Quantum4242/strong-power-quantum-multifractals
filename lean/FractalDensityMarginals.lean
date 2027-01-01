import FractalDensitySpectrum

/-! Exact marginal density matrices of dephased product-energy states.
The zero-energy sector is not silently ignored: it is the sole additional
coherent contribution; when the other marginal has zero-invisible support
the reduced density is exactly the corresponding local dephasing. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalDensityMarginals
open FractalDensitySpectrum FractalEntropyFinite
variable {S R:Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

abbrev Levels {S:Type*} [Fintype S] (E:S→ℝ) := ↥(univ.image E)

def label {S:Type*} [Fintype S] (E:S→ℝ) (i:S):Levels E :=
    ⟨E i,mem_image_of_mem E (mem_univ i)⟩

theorem label_eq {S:Type*} [Fintype S] (E:S→ℝ) (i j:S) :
    label E i=label E j↔E i=E j := Subtype.ext_iff

def productEnergy (E:S→ℝ) (F:R→ℝ) (i:S×R):ℝ:=E i.1*F i.2
def productAmp (a:S→ℂ) (b:R→ℂ) (i:S×R):ℂ:=a i.1*b i.2

def jointDensity (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ) : Matrix (S×R) (S×R) ℂ :=
    dephaseDensity (label (productEnergy E F)) (productAmp a b)

def leftReduction (ρ:Matrix (S×R) (S×R) ℂ) : Matrix S S ℂ :=
    fun i j=>∑ k:R,ρ (i,k) (j,k)
def rightReduction (ρ:Matrix (S×R) (S×R) ℂ) : Matrix R R ℂ :=
    fun i j=>∑ k:S,ρ (k,i) (k,j)

def zeroWeight (E:S→ℝ) (a:S→ℂ) : ℝ :=
    ∑ i,if E i=0 then Complex.normSq (a i) else 0

def pureDensity (a:S→ℂ) : Matrix S S ℂ := fun i j=>a i*conj (a j)

theorem leftReduction_formula (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (hb:(∑ i,Complex.normSq (b i))=1) :
    leftReduction (jointDensity E F a b)=
     (zeroWeight F b:ℂ) • pureDensity a +
     ((1-zeroWeight F b:ℝ):ℂ) • dephaseDensity (label E) a := by
  ext i j
  have hh:(∑ k,(Complex.normSq (b k):ℂ))=1:=by exact_mod_cast hb
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [leftReduction,jointDensity,dephaseDensity,productEnergy,productAmp,pureDensity,label_eq]
  by_cases h:E i=E j
  · simp only [h,if_true]
    have he (k:R):a i*b k*conj (a j*b k)=(a i*conj (a j))*(Complex.normSq (b k):ℂ) := by
      rw [map_mul,←Complex.mul_conj]; ring
    simp_rw [he,←Finset.mul_sum,hh,mul_one]
    push_cast
    ring
  · have he (k:R):E i*F k=E j*F k↔F k=0 := by
      constructor
      · intro he
        have hh':(E i-E j)*F k=0:=by rw [sub_mul,he,sub_self]
        exact (mul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr h)
      · intro h; simp [h]
    simp_rw [he]
    rw [if_neg h,mul_zero,add_zero,zeroWeight,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hz:F k=0
    · simp only [if_pos hz,map_mul,←Complex.mul_conj]; ring
    · simp [hz]

theorem rightReduction_formula (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (ha:(∑ i,Complex.normSq (a i))=1) :
    rightReduction (jointDensity E F a b)=
     (zeroWeight E a:ℂ) • pureDensity b +
     ((1-zeroWeight E a:ℝ):ℂ) • dephaseDensity (label F) b := by
  ext i j
  have hh:(∑ k,(Complex.normSq (a k):ℂ))=1:=by exact_mod_cast ha
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [rightReduction,jointDensity,dephaseDensity,productEnergy,productAmp,pureDensity,label_eq]
  by_cases h:F i=F j
  · simp only [h,if_true]
    have he (k:S):a k*b i*conj (a k*b j)=(b i*conj (b j))*(Complex.normSq (a k):ℂ) := by
      rw [map_mul,←Complex.mul_conj]; ring
    simp_rw [he,←Finset.mul_sum,hh,mul_one]
    push_cast
    ring
  · have he (k:S):E k*F i=E k*F j↔E k=0 := by
      constructor
      · intro he
        have hh':E k*(F i-F j)=0:=by rw [mul_sub,he,sub_self]
        exact (mul_eq_zero.mp hh').resolve_right (sub_ne_zero.mpr h)
      · intro h; simp [h]
    simp_rw [he]
    rw [if_neg h,mul_zero,add_zero,zeroWeight,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hz:E k=0
    · simp only [if_pos hz,map_mul,←Complex.mul_conj]; ring
    · simp [hz]

theorem leftReduction_nozero (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (hb:(∑ i,Complex.normSq (b i))=1) (hz:zeroWeight F b=0) :
    leftReduction (jointDensity E F a b)=dephaseDensity (label E) a := by
  rw [leftReduction_formula E F a b hb,hz]
  simp

theorem rightReduction_nozero (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (ha:(∑ i,Complex.normSq (a i))=1) (hz:zeroWeight E a=0) :
    rightReduction (jointDensity E F a b)=dephaseDensity (label F) b := by
  rw [rightReduction_formula E F a b ha,hz]
  simp

/-- With both invisible-zero hypotheses, the quantum mutual information
of the dephased product state has an exact expression in the entropies
of the two energy-label distributions and their multiplicative product. -/
theorem entropy_congr {A B:Matrix S S ℂ} (h:A=B) (hA:A.IsHermitian) (hB:B.IsHermitian) :
    spectralEntropy A hA=spectralEntropy B hB := by subst B; rfl

theorem dephased_mutual_information (E:S→ℝ) (F:R→ℝ) (a:S→ℂ) (b:R→ℂ)
    (ha:(∑ i,Complex.normSq (a i))=1) (hb:(∑ i,Complex.normSq (b i))=1)
    (hza:zeroWeight E a=0) (hzb:zeroWeight F b=0) :
    let ρ:=jointDensity E F a b
    let hρ:ρ.IsHermitian:=density_hermitian _ _
    let hl:(leftReduction ρ).IsHermitian:=by
      rw [leftReduction_nozero E F a b hb hzb]; exact density_hermitian _ _
    let hr:(rightReduction ρ).IsHermitian:=by
      rw [rightReduction_nozero E F a b ha hza]; exact density_hermitian _ _
    spectralEntropy (leftReduction ρ) hl + spectralEntropy (rightReduction ρ) hr -
        spectralEntropy ρ hρ =
      entropy (groupMass (label E) a)+entropy (groupMass (label F) b)-
        entropy (groupMass (label (productEnergy E F)) (productAmp a b)) := by
  dsimp only
  have hl:=entropy_congr (leftReduction_nozero E F a b hb hzb)
    (by rw [leftReduction_nozero E F a b hb hzb]; exact density_hermitian _ _) (density_hermitian _ _)
  have hr:=entropy_congr (rightReduction_nozero E F a b ha hza)
    (by rw [rightReduction_nozero E F a b ha hza]; exact density_hermitian _ _) (density_hermitian _ _)
  rw [hl,hr,dephase_entropy,dephase_entropy]
  congr 1
  exact dephase_entropy _ _

#print axioms label_eq
#print axioms leftReduction_formula
#print axioms rightReduction_formula
#print axioms leftReduction_nozero
#print axioms rightReduction_nozero
#print axioms entropy_congr
#print axioms dephased_mutual_information
end FractalDensityMarginals
