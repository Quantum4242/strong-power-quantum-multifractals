import FractalTimeEntropyTransfer
import FractalTimeGroupedSpatialTV
noncomputable section
set_option maxHeartbeats 300000
open Finset Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ComplexConjugate Topology
namespace FractalTimeGrouping
open FractalTimeCLT FractalEmpirical FractalProduct FractalDensitySpectrum FractalCesaro FractalIIDMoments FractalWindowKernel
variable {S:Type*} [Fintype S] [DecidableEq S]

def sourceWaveMatrix (W:Matrix S S ℂ) (x:S):Matrix S S ℂ:=
  W*groupMatrix id (fun i=>conj (W x i))

theorem sourceWaveMatrix_gram (W:Matrix S S ℂ) (hW:Wᴴ*W=1) (x:S):
    (sourceWaveMatrix W x)ᴴ*sourceWaveMatrix W x=
      Matrix.diagonal (fun i=>(Complex.normSq (W x i):ℂ)) := by
  unfold sourceWaveMatrix
  rw [groupReadout_gram W hW]
  congr 1
  funext w
  unfold groupMass
  rw [sum_eq_single w]
  · simp
  · intro b hb hne
    simp [hne]
  · simp

theorem sourceWaveMatrix_initial (W:Matrix S S ℂ) (hr:W*Wᴴ=1) (x y:S):
    wave (sourceWaveMatrix W x) (fun _=>1) y= (if y=x then 1 else 0:ℂ) := by
  unfold wave sourceWaveMatrix
  simp_rw [mul_one,Matrix.mul_apply,groupMatrix,id_eq]
  rw [sum_comm]
  have h (i:S):(∑ j:S,W y i*(if i=j then conj (W x i) else 0))=W y i*conj (W x i):=by
    rw [sum_eq_single i]
    · simp
    · intro j hj hne
      simp [Ne.symm hne]
    · simp
  simp_rw [h]
  have hh:=congrArg (fun M:Matrix S S ℂ=>M y x) hr
  rw [Matrix.mul_apply] at hh
  simpa [Matrix.conjTranspose_apply,Matrix.one_apply] using hh

theorem sourceRow_norm (W:Matrix S S ℂ) (hr:W*Wᴴ=1) (x:S):
    ∑ i,Complex.normSq (W x i)=1:=by
  have h:=congrArg (fun M:Matrix S S ℂ=>M x x) hr
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Matrix.one_apply,if_pos rfl] at h
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_sum] using h

theorem phase_diff_sq_bound (e t:ℝ):
    Complex.normSq (phase e t-1)≤(if e=0 then 0 else 4) := by
  by_cases he:e=0
  · simp [he,phase]
  · rw [if_neg he,←Complex.sq_norm]
    have h:‖phase e t-1‖≤2:=by
      calc
        _≤‖phase e t‖+‖(1:ℂ)‖:=norm_sub_le _ _
        _=2:=by rw [phase_norm,norm_one]; norm_num
    nlinarith [norm_nonneg (phase e t-1)]

theorem source_uniform_zero_bound (W:Matrix S S ℂ) (hW:Wᴴ*W=1) (hr:W*Wᴴ=1)
    (x:S) (e:S→ℝ) (t:ℝ):
    (∑ y,|Complex.normSq (wave (sourceWaveMatrix W x) (fun i=>phase (e i) t) y)-
      (if y=x then 1 else 0)|)≤4*Real.sqrt (∑ i,if e i≠0 then Complex.normSq (W x i) else 0) := by
  let B:=sourceWaveMatrix W x
  let p:S→ℝ:=fun i=>Complex.normSq (W x i)
  let m:=∑ i,if e i≠0 then p i else 0
  have hm:0≤m:=sum_nonneg fun i _=>by split_ifs <;> simp [p,Complex.normSq_nonneg]
  have hgram:=sourceWaveMatrix_gram W hW x
  have hp:=sourceRow_norm W hr x
  let u:S→ℂ:=wave B (fun i=>phase (e i) t)
  let v:S→ℂ:=wave B (fun _=>1)
  have hu:∑ y,Complex.normSq (u y)≤1:=by
    unfold u
    rw [wave_normSq_sum B p hgram]
    simpa [←Complex.sq_norm,phase_norm,p] using hp.le
  have hv:∑ y,Complex.normSq (v y)≤1:=by
    unfold v
    rw [wave_normSq_sum B p hgram]
    simpa [p] using hp.le
  have hd:∑ y,Complex.normSq (u y-v y)≤4*m:=by
    unfold u v
    simp_rw [wave_sub]
    rw [wave_normSq_sum B p hgram,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have h:=mul_le_mul_of_nonneg_left (phase_diff_sq_bound (e i) t) (Complex.normSq_nonneg (W x i))
    by_cases he:e i=0 <;> simp [he,p] at h ⊢ <;> linarith
  have hh:=l1_probability_difference u v (4*m) (by positivity) hu hv hd
  rw [Real.sqrt_mul (by norm_num:0≤(4:ℝ)),show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : 0≤(2:ℝ))]] at hh
  simp_rw [v,B,sourceWaveMatrix_initial W hr x] at hh
  have hdelta (y:S):Complex.normSq (if y=x then (1:ℂ) else 0)=(if y=x then (1:ℝ) else 0):=by
    split_ifs <;> simp
  simp_rw [hdelta] at hh
  unfold u B m p at hh
  linarith

#print axioms sourceWaveMatrix_gram
#print axioms sourceWaveMatrix_initial
#print axioms sourceRow_norm
#print axioms phase_diff_sq_bound
#print axioms source_uniform_zero_bound

variable {V:Type*} [Fintype V] [DecidableEq V]

def zeroWeight (U:Matrix V V ℂ) (x:V) (E:V→ℝ):ℝ :=
  ∑ i,if E i=0 then Complex.normSq (U x i) else 0

def initialDelta (x:V) (n:ℕ) (y:Fin n→V):ℝ:=if y=(fun _=>x) then 1 else 0

def zeroWordProb (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℝ) (n:ℕ) (t:ℝ) (y:Fin n→V):ℝ:=
  Complex.normSq (wave (sourceWaveMatrix (tensor (K:=Fin n) U) (fun _=>x))
      (fun w=>phase (c*(∏ i,E (w i))) t) y)

theorem visible_nonzero_product_mass (U:Matrix V V ℂ) (x:V) (E:V→ℝ)
    (hu:∑ i,Complex.normSq (U x i)=1) (n:ℕ):
    (∑ w:Fin n→V,if (∏ i,E (w i))≠0 then prob (fun i=>Complex.normSq (U x i)) w else 0)=
      (1-zeroWeight U x E)^n := by
  have hp:(∑ i:V,if E i≠0 then Complex.normSq (U x i) else 0)=1-zeroWeight U x E:=by
    unfold zeroWeight
    rw [←hu,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h:E i=0 <;> simp [h]
  have h (w:Fin n→V):(if (∏ i,E (w i))≠0 then prob (fun i=>Complex.normSq (U x i)) w else 0)=
      ∏ i,if E (w i)≠0 then Complex.normSq (U x (w i)) else 0:=by
    by_cases hh:(∏ i,E (w i))≠0
    · have ht (i:Fin n):E (w i)≠0:=prod_ne_zero_iff.mp hh i (mem_univ i)
      simp [hh,ht,prob]
    · rw [if_neg hh]
      obtain ⟨i,hi,he⟩:=prod_eq_zero_iff.mp (not_ne_iff.mp hh)
      exact (prod_eq_zero hi (by simp [he])).symm
  simp_rw [h]
  rw [←Fintype.prod_sum (fun (_:Fin n) i=>if E i≠0 then Complex.normSq (U x i) else 0),hp]
  simp

theorem tensor_right_isometry {K:Type*} [Fintype K] (U:Matrix V V ℂ) (hr:U*Uᴴ=1):
    tensor (K:=K) U*(tensor (K:=K) U)ᴴ=1 := by
  rw [tensor_conjTranspose,←tensor_mul,hr,tensor_one]

theorem tensor_row_weight {K:Type*} [Fintype K] (U:Matrix V V ℂ) (x:V) (w:K→V):
    Complex.normSq (tensor U (fun _=>x) w)=prob (fun i=>Complex.normSq (U x i)) w:=by
  simp [tensor,prob]

theorem zeroWord_uniform_bound (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (hr:U*Uᴴ=1)
    (x:V) (E:V→ℝ) (c:ℝ) (hc:0<c) (n:ℕ) (t:ℝ):
    (∑ y:Fin n→V,|zeroWordProb U x E c n t y-initialDelta x n y|)≤
      4*Real.sqrt ((1-zeroWeight U x E)^n) := by
  have hclass : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  have hW:=tensor_isometry (K:=Fin n) U hU
  have hWr:=tensor_right_isometry (K:=Fin n) U hr
  rw [hclass] at hW hWr
  have h:=source_uniform_zero_bound (tensor (K:=Fin n) U) hW hWr (fun _=>x) (fun w=>c*(∏ i,E (w i))) t
  have hcn:c≠0:=hc.ne'
  simp only [tensor_row_weight,mul_ne_zero_iff,hcn,true_and] at h
  have hmass:(∑ w:Fin n→V,if c≠0∧(∏ i,E (w i))≠0 then prob (fun i=>Complex.normSq (U x i)) w else 0)=(1-zeroWeight U x E)^n:=by
    rw [←visible_nonzero_product_mass U x E (sourceRow_norm U hr x) n]
    apply sum_congr rfl
    intro w hw
    by_cases hh:(∏ i,E (w i))≠0 <;> simp [hcn,hh]
  rw [hmass] at h
  exact h

#print axioms visible_nonzero_product_mass
#print axioms tensor_right_isometry
#print axioms tensor_row_weight
#print axioms zeroWord_uniform_bound

theorem zeroWordProb_sum (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (hr:U*Uᴴ=1)
    (x:V) (E:V→ℝ) (c:ℝ) (n:ℕ) (t:ℝ):
    ∑ y:Fin n→V,zeroWordProb U x E c n t y=1 := by
  let W:Matrix (Fin n→V) (Fin n→V) ℂ:=tensor U
  have hclass : @Pi.instFintype (Fin n) (fun _=>V) (Classical.decEq _) _ _ = (inferInstance : Fintype (Fin n→V)):=Subsingleton.elim _ _
  have hW:=tensor_isometry (K:=Fin n) U hU
  have hWr:=tensor_right_isometry (K:=Fin n) U hr
  rw [hclass] at hW hWr
  unfold zeroWordProb
  have hg:=sourceWaveMatrix_gram W hW (fun _=>x)
  rw [wave_normSq_sum _ _ hg]
  simp only [←Complex.sq_norm,phase_norm,one_pow,mul_one]
  simpa only [←Complex.sq_norm] using sourceRow_norm W hWr (fun _=>x)

theorem zeroWordProb_nonneg (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℝ) (n:ℕ) (t:ℝ) (y:Fin n→V):
    0≤zeroWordProb U x E c n t y:=Complex.normSq_nonneg _

theorem zeroWordProb_le_one (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (hr:U*Uᴴ=1)
    (x:V) (E:V→ℝ) (c:ℝ) (n:ℕ) (t:ℝ) (y:Fin n→V):
    zeroWordProb U x E c n t y≤1:=by
  rw [←zeroWordProb_sum U hU hr x E c n t]
  exact single_le_sum (fun z _=>zeroWordProb_nonneg U x E c n t z) (mem_univ y)

theorem zeroWordProb_continuous (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℝ) (n:ℕ) (y:Fin n→V):
    Continuous (fun t=>zeroWordProb U x E c n t y):=by
  unfold zeroWordProb wave
  apply Complex.continuous_normSq.comp
  apply continuous_finsetSum univ
  intro w hw
  exact continuous_const.mul (continuous_phase _)

def zeroLawProb (U:Matrix V V ℂ) (x:V) (E:V→ℝ) (c:ℝ) (n:ℕ) (ν:Measure ℝ) (y:Fin n→V):ℝ:=
  ∫ t,zeroWordProb U x E c n t y ∂ν

theorem zeroWordProb_integrable (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (hr:U*Uᴴ=1)
    (x:V) (E:V→ℝ) (c:ℝ) (n:ℕ) (ν:Measure ℝ) [IsProbabilityMeasure ν] (y:Fin n→V):
    Integrable (fun t=>zeroWordProb U x E c n t y) ν:=by
  apply Integrable.of_bound (zeroWordProb_continuous U x E c n y).aestronglyMeasurable 1
  exact Eventually.of_forall fun t=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (zeroWordProb_nonneg U x E c n t y)]
    exact zeroWordProb_le_one U hU hr x E c n t y

theorem zeroLaw_uniform_bound (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (hr:U*Uᴴ=1)
    (x:V) (E:V→ℝ) (c:ℝ) (hc:0<c) (n:ℕ) (ν:Measure ℝ) [IsProbabilityMeasure ν]:
    (∑ y:Fin n→V,|zeroLawProb U x E c n ν y-initialDelta x n y|)≤4*Real.sqrt ((1-zeroWeight U x E)^n) := by
  let f:(Fin n→V)→ℝ→ℝ:=fun y t=>zeroWordProb U x E c n t y-initialDelta x n y
  have hf (y:Fin n→V):Integrable (f y) ν:=(zeroWordProb_integrable U hU hr x E c n ν y).sub (integrable_const _)
  have hfa (y:Fin n→V):Integrable (fun t=>|f y t|) ν:=(hf y).abs
  have hsum : Integrable (fun t=>∑ y:Fin n→V,|f y t|) ν:=by
    apply Integrable.of_bound ((continuous_finsetSum univ fun y _=>
      ((zeroWordProb_continuous U x E c n y).sub continuous_const).abs).aestronglyMeasurable) (4*Real.sqrt ((1-zeroWeight U x E)^n))
    exact Eventually.of_forall fun t=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _=>abs_nonneg _)]
      exact zeroWord_uniform_bound U hU hr x E c hc n t
  calc
    _=∑ y:Fin n→V,|∫ t,f y t ∂ν|:=by
      apply sum_congr rfl
      intro y hy
      unfold f zeroLawProb
      rw [integral_sub (zeroWordProb_integrable U hU hr x E c n ν y) (integrable_const _)]
      simp
    _≤∑ y:Fin n→V,∫ t,|f y t| ∂ν:=sum_le_sum fun _ _=>abs_integral_le_integral_abs
    _=∫ t,∑ y:Fin n→V,|f y t| ∂ν:=by rw [integral_finsetSum univ (fun y _=>hfa y)]
    _≤∫ _t:ℝ,4*Real.sqrt ((1-zeroWeight U x E)^n) ∂ν:=by
      apply integral_mono hsum (integrable_const _)
      intro t
      exact zeroWord_uniform_bound U hU hr x E c hc n t
    _=_:=by simp

#print axioms zeroWordProb_sum
#print axioms zeroWordProb_le_one
#print axioms zeroWordProb_integrable
#print axioms zeroLaw_uniform_bound

theorem zeroWeight_delta (U:Matrix V V ℂ) (hr:U*Uᴴ=1) (x:V) (E:V→ℝ):
    0≤1-zeroWeight U x E:=by
  unfold zeroWeight
  rw [←sourceRow_norm U hr x]
  apply sub_nonneg.mpr
  exact sum_le_sum fun i _=>by split_ifs <;> simp [Complex.normSq_nonneg]

theorem zeroLaw_l1_limit (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (hr:U*Uᴴ=1)
    (x:V) (E:V→ℝ) (h0:0<zeroWeight U x E) (c:ℕ→ℝ) (hc:∀ n,0<c n)
    (ν:ℕ→Measure ℝ) [∀ n,IsProbabilityMeasure (ν n)]:
    Tendsto (fun n=>∑ y:Fin n→V,|zeroLawProb U x E (c n) n (ν n) y-initialDelta x n y|) atTop (𝓝 0) := by
  have h:=tendsto_pow_atTop_nhds_zero_of_lt_one (zeroWeight_delta U hr x E) (show 1-zeroWeight U x E<1 by linarith)
  have hh:=h.sqrt.const_mul 4
  simp only [Real.sqrt_zero,mul_zero] at hh
  exact squeeze_zero (fun n=>sum_nonneg fun _ _=>abs_nonneg _) (fun n=>zeroLaw_uniform_bound U hU hr x E (c n) (hc n) n (ν n)) hh

open FractalEntropyFinite in
theorem zeroLaw_entropy_rate (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (hr:U*Uᴴ=1)
    (x:V) (E:V→ℝ) (h0:0<zeroWeight U x E) (c:ℕ→ℝ) (hc:∀ n,0<c n)
    (ν:ℕ→Measure ℝ) [∀ n,IsProbabilityMeasure (ν n)]:
    Tendsto (fun n=>entropy (zeroLawProb U x E (c n) n (ν n))/(n:ℝ)) atTop (𝓝 0) := by
  letI : Nonempty V := ⟨x⟩
  have h0' (n:ℕ) (y:Fin n→V):0≤zeroLawProb U x E (c n) n (ν n) y:=by
    unfold zeroLawProb
    exact integral_nonneg (fun t=>zeroWordProb_nonneg _ _ _ _ _ _ _)
  have h1' (n:ℕ) (y:Fin n→V):zeroLawProb U x E (c n) n (ν n) y≤1:=by
    unfold zeroLawProb
    calc
      _≤∫ _t:ℝ,(1:ℝ) ∂ν n:=integral_mono (zeroWordProb_integrable U hU hr x E (c n) n (ν n) y)
        (integrable_const _) (fun t=>zeroWordProb_le_one U hU hr x E (c n) n t y)
      _=_:=by simp
  have hd (n:ℕ):entropy (initialDelta x n)=0:=by
    unfold entropy initialDelta
    apply sum_eq_zero
    intro y hy
    split_ifs <;> simp
  have hh:=word_entropy_l1_transfer (fun n=>zeroLawProb U x E (c n) n (ν n)) (initialDelta x) h0'
    (fun n y=>by unfold initialDelta; split_ifs <;> norm_num) h1'
    (fun n y=>by unfold initialDelta; split_ifs <;> norm_num) (zeroLaw_l1_limit U hU hr x E h0 c hc ν)
  simpa [hd] using hh

#print axioms zeroWeight_delta
#print axioms zeroLaw_l1_limit
#print axioms zeroLaw_entropy_rate
end FractalTimeGrouping

