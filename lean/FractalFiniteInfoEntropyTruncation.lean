import FractalFiniteInfoEntropyThreshold

noncomputable section
open Classical Finset
open scoped BigOperators
namespace FractalFiniteInfoEntropy
open FractalEntropyFinite
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

def restrictedMass (p:S→ℝ) (P:S→Prop) [DecidablePred P] : ℝ :=
  ∑ i,if P i then p i else 0

def restrictedLaw (p:S→ℝ) (P:S→Prop) [DecidablePred P] (i:S) : ℝ :=
  (if P i then p i else 0)/restrictedMass p P

lemma restrictedLaw_sum (p:S→ℝ) (P:S→Prop) [DecidablePred P] (h:0<restrictedMass p P):
    ∑ i,restrictedLaw p P i=1 := by
  unfold restrictedLaw
  rw [←Finset.sum_div]
  change restrictedMass p P/restrictedMass p P=1
  exact div_self h.ne'

lemma restrictedLaw_nonneg (p:S→ℝ) (P:S→Prop) [DecidablePred P] (hp:∀ i,0≤p i)
    (h:0<restrictedMass p P) (i:S) : 0≤restrictedLaw p P i :=
  div_nonneg (ite_nonneg (hp i) le_rfl) h.le

lemma restrictedMass_complement (p:S→ℝ) (P:S→Prop) [DecidablePred P] (hs:∑ i,p i=1) :
    restrictedMass p P + restrictedMass p (fun i=>¬P i)=1 := by
  unfold restrictedMass
  rw [←Finset.sum_add_distrib]
  simpa only [show ∀ i,(if P i then p i else 0)+(if ¬P i then p i else 0)=p i from fun i=>by
    by_cases hi:P i <;> simp [hi]] using hs

lemma restrictedEntropy_split (p:S→ℝ) (P:S→Prop) [DecidablePred P]
    (h:0<restrictedMass p P) (h':0<restrictedMass p (fun i=>¬P i)) :
    entropy p = Real.negMulLog (restrictedMass p P)+Real.negMulLog (restrictedMass p (fun i=>¬P i))+
      restrictedMass p P*entropy (restrictedLaw p P)+
      restrictedMass p (fun i=>¬P i)*entropy (restrictedLaw p (fun i=>¬P i)) := by
  have he (P:S→Prop) [DecidablePred P] (h:0<restrictedMass p P) :
      entropy (fun i=>if P i then p i else 0)=
        Real.negMulLog (restrictedMass p P)+restrictedMass p P*entropy (restrictedLaw p P) := by
    have hfun : (fun i=>if P i then p i else 0) =
        fun i=>restrictedMass p P*restrictedLaw p P i := by
      funext i
      unfold restrictedLaw
      field_simp
    rw [hfun,entropy_scale,restrictedLaw_sum p P h,one_mul]
  have hh : entropy p=entropy (fun i=>if P i then p i else 0)+
      entropy (fun i=>if ¬P i then p i else 0) := by
    unfold entropy
    rw [←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi:P i <;> simp [hi]
  rw [hh,he P h,he (fun i=>¬P i) h']
  ring

lemma restrictedCollision_le (p:S→ℝ) (P:S→Prop) [DecidablePred P]
    (h:0<restrictedMass p P) :
    ∑ i,restrictedLaw p P i^2≤(∑ i,p i^2)/(restrictedMass p P)^2 := by
  unfold restrictedLaw
  simp_rw [div_pow,←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum
  intro i _
  split <;> simp [sq_nonneg]

lemma restrictedEntropy_lower (p:S→ℝ) (P:S→Prop) [DecidablePred P]
    (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (L C:ℝ)
    (hcol:∑ i,p i^2≤Real.exp (C-L)) (h:0<restrictedMass p P) :
    restrictedMass p P*L - restrictedMass p P*C +
      2*restrictedMass p P*Real.log (restrictedMass p P)≤
      restrictedMass p P*entropy (restrictedLaw p P) := by
  let q:=restrictedLaw p P
  let m:=restrictedMass p P
  have hq:=restrictedLaw_nonneg p P hp h
  have hqs:=restrictedLaw_sum p P h
  have hc:=restrictedCollision_le p P h
  have hpos : 0<∑ i,q i^2 := by
    simpa [FractalPairEntropy.moment,Real.rpow_natCast] using moment_pos q hq hqs 2
  have hbound : ∑ i,q i^2≤Real.exp (C-L)/m^2:=hc.trans (div_le_div_of_nonneg_right hcol (sq_nonneg _))
  have hh:=Real.log_le_log hpos hbound
  rw [Real.log_div (Real.exp_ne_zero _) (pow_ne_zero _ h.ne'),Real.log_exp,Real.log_pow] at hh
  have hE:=entropy_lower_purity q hq hqs
  have h₁:=mul_le_mul_of_nonneg_left hh h.le
  have h₂:=mul_le_mul_of_nonneg_left hE h.le
  change m*Real.log (∑ i,q i^2)≤m*(C-L-2*Real.log m) at h₁
  change m*(-Real.log (∑ i,q i^2))≤m*entropy q at h₂
  change m*L-m*C+2*m*Real.log m≤m*entropy q
  nlinarith

/-- Uniform entropy scaling on every positive-mass truncation, using
only the already-certified collision exponent and total entropy upper
bound. No pointwise local limit theorem, and no assumption on how the
truncating set depends on n, is required. -/
theorem restrictedEntropy_scale (p:S→ℝ) (P:S→Prop) [DecidablePred P]
    (hp:∀ i,0≤p i) (hs:∑ i,p i=1) (L C:ℝ) (hC:0≤C)
    (hcol:∑ i,p i^2≤Real.exp (C-L)) (hH:entropy p≤L+C)
    (h:0<restrictedMass p P) (h':0<restrictedMass p (fun i=>¬P i)) :
    |restrictedMass p P*entropy (restrictedLaw p P)-restrictedMass p P*L|≤2*C+2 := by
  let m:=restrictedMass p P
  let n:=restrictedMass p (fun i=>¬P i)
  have hm : m+n=1:=restrictedMass_complement p P hs
  have hm1 : m≤1:=by linarith
  have hn1 : n≤1:=by linarith
  have hl:=restrictedEntropy_lower p P hp hs L C hcol h
  have hl':=restrictedEntropy_lower p (fun i=>¬P i) hp hs L C hcol h'
  have he:=restrictedEntropy_split p P h h'
  have hml:=Real.negMulLog_le_one_sub_self h.le
  have hnl:=Real.negMulLog_le_one_sub_self h'.le
  rw [Real.negMulLog_def] at hml hnl
  have hm0:=Real.negMulLog_nonneg h.le hm1
  have hn0:=Real.negMulLog_nonneg h'.le hn1
  change m*L-m*C+2*m*Real.log m≤_ at hl
  change n*L-n*C+2*n*Real.log n≤_ at hl'
  change _=Real.negMulLog m+Real.negMulLog n+_+_ at he
  have h1 := mul_le_mul_of_nonneg_right hm1 hC
  have h2 := mul_le_mul_of_nonneg_right hn1 hC
  rw [abs_le]
  change -(2*C+2)≤_ - m*L ∧ _ - m*L≤2*C+2
  constructor
  · nlinarith
  · have hz : m*L+n*L=L:=by rw [←add_mul,hm,one_mul]
    nlinarith

#print axioms restrictedEntropy_split
#print axioms restrictedCollision_le
#print axioms restrictedEntropy_lower
#print axioms restrictedEntropy_scale
end FractalFiniteInfoEntropy
