import FractalEmpirical
import FractalLatticeEntropy

noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalIIDMoments
open FractalEmpirical
variable {V K:Type*} [Fintype V] [DecidableEq V] [Fintype K]

def mean (p f:V→ℝ):ℝ:=∑ v,p v*f v
def variance (p f:V→ℝ):ℝ:=∑ v,p v*(f v-mean p f)^2

theorem variance_nonneg (p f:V→ℝ) (hp:∀ v,0≤p v):0≤variance p f :=
  Finset.sum_nonneg fun v _=>mul_nonneg (hp v) (sq_nonneg _)

theorem centered_mean_zero (p f:V→ℝ) (hs:∑ v,p v=1):
    ∑ v,p v*(f v-mean p f)=0 := by
  simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul]
  simp [mean]

def centeredLabelSum (p f:V→ℝ) (w:K→V):ℝ:=∑ i,(f (w i)-mean p f)

theorem centered_sum_zero (p f:V→ℝ) (hs:∑ v,p v=1):
    expect (K:=K) p (centeredLabelSum p f)=0 := by
  unfold centeredLabelSum
  rw [expect_sum p (fun i w=>f (w i)-mean p f)]
  simp_rw [coordinate_expect p hs _ (fun v=>f v-mean p f),centered_mean_zero p f hs]
  simp

theorem centered_pair_moment (p f:V→ℝ) (hs:∑ v,p v=1) (i j:K):
    expect p (fun w=>(f (w i)-mean p f)*(f (w j)-mean p f)) =
      if i=j then variance p f else 0 := by
  by_cases h:i=j
  · subst j
    simp only [ite_true,←pow_two]
    exact coordinate_expect p hs i (fun v=>(f v-mean p f)^2)
  · rw [if_neg h,distinct_coordinate_expect p hs i j h (fun v=>f v-mean p f) (fun v=>f v-mean p f),centered_mean_zero p f hs,zero_mul]

theorem centered_sum_variance (p f:V→ℝ) (hs:∑ v,p v=1):
    expect (K:=K) p (fun w=>(centeredLabelSum p f w)^2)=
      (Fintype.card K:ℝ)*variance p f := by
  have h : (fun w:K→V=>(centeredLabelSum p f w)^2) =
      (fun w=>∑ i,∑ j,(f (w i)-mean p f)*(f (w j)-mean p f)) := by
    funext w
    unfold centeredLabelSum
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [h,expect_sum]
  simp_rw [expect_sum,centered_pair_moment p f hs]
  simp

theorem expect_add (p:V→ℝ) (f g:(K→V)→ℝ):
    expect p (fun w=>f w+g w)=expect p f+expect p g := by
  simp [FractalEmpirical.expect,mul_add,Finset.sum_add_distrib]

theorem expect_const (p:V→ℝ) (hs:∑ v,p v=1) (c:ℝ):
    expect (K:=K) p (fun _=>c)=c := by
  rw [show (fun _:K→V=>c)=(fun _=>c*1) by simp,expect_const_mul,expect_one p hs,mul_one]

/-- Exact finite-word additive second moment around any deterministic
center. The covariance of distinct coordinates vanishes. -/
theorem shifted_sum_second (p f:V→ℝ) (hs:∑ v,p v=1) (c:ℝ):
    expect (K:=K) p (fun w=>((∑ i,f (w i))-c)^2) =
      (Fintype.card K:ℝ)*variance p f+((Fintype.card K:ℝ)*mean p f-c)^2 := by
  let d:ℝ:=(Fintype.card K:ℝ)*mean p f-c
  have he (w:K→V): (∑ i,f (w i))-c = centeredLabelSum p f w+d:=by
    unfold centeredLabelSum d
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  simp_rw [he,add_sq]
  rw [expect_add,expect_add,centered_sum_variance p f hs,expect_const p hs]
  have hmid : expect p (fun w:K→V=>2*centeredLabelSum p f w*d)=0 := by
    simp_rw [show ∀ t:ℝ,2*t*d= (2*d)*t from fun t=>by ring]
    rw [expect_const_mul,centered_sum_zero p f hs, mul_zero]
  rw [hmid,add_zero]

def intLabelSum (a:V→ℤ) (w:K→V):ℤ:=∑ i,a (w i)

def roundCenter (p:V→ℝ) (a:V→ℤ) (n:ℕ):ℤ:=
  ⌊(n:ℝ)*mean p (fun v=>(a v:ℝ))⌋

theorem integer_rounded_second (p:V→ℝ) (a:V→ℤ) (hs:∑ v,p v=1) :
    expect (K:=K) p (fun w=>(((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)^2)) ≤
      (Fintype.card K:ℝ)*variance p (fun v=>(a v:ℝ))+1 := by
  let f:V→ℝ:=fun v=>(a v:ℝ)
  let d:ℝ:=(Fintype.card K:ℝ)*mean p f
  let c:ℤ:=roundCenter p a (Fintype.card K)
  have hc:c=⌊d⌋:=rfl
  have he (w:K→V): (((intLabelSum a w-c:ℤ):ℝ)^2)=((∑ i,f (w i))-(c:ℝ))^2:=by
    simp [intLabelSum,f]
  change expect p (fun w:K→V=>(((intLabelSum a w-c:ℤ):ℝ)^2)) ≤ _
  simp_rw [he]
  rw [shifted_sum_second p f hs]
  have h0:0≤d-(c:ℝ):=by rw [hc]; exact sub_nonneg.mpr (Int.floor_le d)
  have h1:d-(c:ℝ)≤1:=by rw [hc]; linarith [Int.lt_floor_add_one d]
  have hh:(d-(c:ℝ))^2≤1:=by nlinarith
  change (Fintype.card K:ℝ)*variance p f+(d-(c:ℝ))^2≤_
  linarith

theorem rounded_coordinate_bound (p:V→ℝ) (a:V→ℤ) (hp:∀ i,0≤p i) (hs:∑ v,p v=1):
    expect (K:=K) p (fun w=>(((intLabelSum a w-roundCenter p a (Fintype.card K):ℤ):ℝ)^2)) ≤
      (variance p (fun v=>(a v:ℝ))+1)*((Fintype.card K:ℝ)+1) := by
  have h:=integer_rounded_second (K:=K) p a hs
  have hv:=variance_nonneg p (fun v=>(a v:ℝ)) hp
  have hn:0≤(Fintype.card K:ℝ):=Nat.cast_nonneg _
  nlinarith

section Grouped
open FractalDensitySpectrum FractalLatticeEntropy
variable {W:Type*} [Fintype W] [DecidableEq W]

def wordAmp (b:V→ℂ) (w:K→V):ℂ:=∏ i,b (w i)

theorem wordAmp_normSq (b:V→ℂ) (w:K→V):
    Complex.normSq (wordAmp b w)=prob (fun v=>Complex.normSq (b v)) w := by
  unfold wordAmp prob
  rw [map_prod]

theorem wordAmp_normalized (b:V→ℂ) (hb:∑ v,Complex.normSq (b v)=1):
    ∑ w:K→V,Complex.normSq (wordAmp b w)=1 := by
  simp_rw [wordAmp_normSq]
  have h:=expect_one (K:=K) (fun v=>Complex.normSq (b v)) hb
  simpa [FractalEmpirical.expect] using h

/-- Pushforward expectation for grouped spectral mass. -/
theorem grouped_moment (E:(K→V)→W) (b:V→ℂ) (f:W→ℝ):
    ∑ i,groupMass E (wordAmp b) i*f i =
     expect (fun v=>Complex.normSq (b v)) (fun w=>f (E w)) := by
  unfold groupMass FractalEmpirical.expect
  simp_rw [wordAmp_normSq,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  simp_rw [ite_mul,zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Entropy of a genuine iid-word dephased state grows at most logarithmically
in depth, whenever its energy classes admit an injective torsion/lattice
label and the integer component is additive across letters. -/
theorem iid_dephase_entropy_log [Nonempty W] {A:Type*} [Fintype A] [Nonempty A]
    {r:ℕ} (b:V→ℂ) (hb:∑ v,Complex.normSq (b v)=1)
    (E:(K→V)→W) (z:W→Fin r→ℤ) (s:W→A)
    (hlabel:Function.Injective (fun w=>(s w,z w))) (a:V→Fin r→ℤ)
    (ha:∀ w k,z (E w) k=intLabelSum (fun v=>a v k) w)
    (M:ℝ) (hM:0≤M) (hvar:∀ k,variance (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ))+1≤M):
    spectralEntropy (dephaseDensity E (wordAmp b)) (density_hermitian E (wordAmp b))≤
      (r:ℝ)/2*Real.log ((Fintype.card K:ℝ)+1)+Real.log (Fintype.card A:ℝ)+r*(Real.log 3+Real.sqrt M) := by
  let p:V→ℝ:=fun v=>Complex.normSq (b v)
  let c:Fin r→ℤ:=fun k=>roundCenter p (fun v=>a v k) (Fintype.card K)
  apply dephase_lattice_log_scale E (wordAmp b) (wordAmp_normalized b hb) z s hlabel c (Fintype.card K) M hM
  intro k
  rw [grouped_moment E b (fun w=>(((z w k-c k:ℤ):ℝ)^2))]
  simp_rw [ha]
  have h:=rounded_coordinate_bound (K:=K) p (fun v=>a v k)
      (fun _=>Complex.normSq_nonneg _) hb
  change expect p (fun w:K→V=>(((intLabelSum (fun v=>a v k) w-roundCenter p (fun v=>a v k) (Fintype.card K):ℤ):ℝ)^2))≤_
  exact h.trans (mul_le_mul_of_nonneg_right (hvar k) (by positivity))

/-- An explicit depth-independent choice of moment constant. -/
theorem iid_dephase_entropy_log_explicit [Nonempty W] {A:Type*} [Fintype A] [Nonempty A]
    {r:ℕ} (b:V→ℂ) (hb:∑ v,Complex.normSq (b v)=1)
    (E:(K→V)→W) (z:W→Fin r→ℤ) (s:W→A)
    (hlabel:Function.Injective (fun w=>(s w,z w))) (a:V→Fin r→ℤ)
    (ha:∀ w k,z (E w) k=intLabelSum (fun v=>a v k) w):
    spectralEntropy (dephaseDensity E (wordAmp b)) (density_hermitian E (wordAmp b))≤
      (r:ℝ)/2*Real.log ((Fintype.card K:ℝ)+1)+Real.log (Fintype.card A:ℝ)+
      r*(Real.log 3+Real.sqrt (1+∑ k,variance (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ)))) := by
  let M:=1+∑ k,variance (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ))
  have hv (k:Fin r):0≤variance (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ)):=
      variance_nonneg _ _ (fun _=>Complex.normSq_nonneg _)
  have hM:0≤M:=by
    dsimp [M]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _=>hv k)
  have hvar (k:Fin r):variance (fun v=>Complex.normSq (b v)) (fun v=>(a v k:ℝ))+1≤M := by
    have h:=Finset.single_le_sum (s:=Finset.univ) (fun j _=>hv j) (Finset.mem_univ k)
    dsimp [M]
    linarith
  exact iid_dephase_entropy_log b hb E z s hlabel a ha M hM hvar

end Grouped

#print axioms wordAmp_normSq
#print axioms wordAmp_normalized
#print axioms grouped_moment
#print axioms iid_dephase_entropy_log
#print axioms iid_dephase_entropy_log_explicit
#print axioms variance_nonneg
#print axioms centered_mean_zero
#print axioms centered_sum_zero
#print axioms centered_pair_moment
#print axioms centered_sum_variance
#print axioms expect_add
#print axioms expect_const
#print axioms shifted_sum_second
#print axioms integer_rounded_second
#print axioms rounded_coordinate_bound
end FractalIIDMoments
