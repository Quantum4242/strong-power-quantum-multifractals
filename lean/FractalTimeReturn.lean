import FractalTimeShell
import FractalTimeAntiConcentration
import FractalPhaseRigidity
import FractalRankReturn

noncomputable section
open Finset Classical MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ComplexConjugate
namespace FractalTimeCLT
open FractalCesaro FractalWindowKernel FractalTimeGrouping FractalEmpirical FractalIIDMoments
variable {S:Type*} [Fintype S] [DecidableEq S]

def scalarReturn (p E:S→ℝ) (T:ℝ):ℂ :=
  avg (fun t=>(Complex.normSq (amplitude E (fun i=>(p i:ℂ)) t):ℂ)) T

def slowMass (p E:S→ℝ) (T u:ℝ):ℝ:=∑ i,if T*|E i|≤u then p i else 0
def shellMass (p E:S→ℝ) (T u v:ℝ):ℝ:=∑ i,if u<T*|E i|∧T*|E i|<v then p i else 0
def productCollision (p E:S→ℝ):ℝ:=∑ i,∑ j,if E i=E j then p i*p j else 0

theorem scalarReturn_error (p E:S→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (T u v c:ℝ) (hT:0<T) (hu:0≤u) (hv:0<v) (hc:0<c)
    (hgap:∀ i j,E i≠E j→c*max |E i| |E j|≤|E i-E j|):
    ‖scalarReturn p E T-(slowMass p E T u^2:ℝ)‖ ≤
      max (2*u) (2/(c*v))+2*shellMass p E T u v+productCollision p E := by
  let P:S→Prop:=fun i=>T*|E i|≤u
  let Q:S→Prop:=fun i=>v≤T*|E i|
  let q:S→ℝ:=fun i=>if P i∨Q i then 0 else p i
  let a:=max (2*u) (2/(c*v))
  have ha:0≤a:=by positivity
  have hslow:((slowMass p E T u^2:ℝ):ℂ)=∑ i,∑ j,
      if P i∧P j then (p i:ℂ)*(p j:ℂ) else 0 := by
    unfold slowMass
    rw [Complex.ofReal_pow,Complex.ofReal_sum,pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    change (↑(if P i then p i else 0):ℂ)*↑(if P j then p j else 0)=_
    by_cases hi':P i <;> by_cases hj':P j <;> simp [hi',hj']
  rw [scalarReturn,average_expansion,hslow,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib,coeff,Complex.conj_ofReal]
  have hpoint (i j:S):
    ‖(p i:ℂ)*(p j:ℂ)*avg (phase (E i-E j)) T-(if P i∧P j then (p i:ℂ)*(p j:ℂ) else 0)‖≤
      p i*p j*a+q i*p j+p i*q j+(if E i=E j then p i*p j else 0) := by
    by_cases hret:(P i∨Q i)∧(P j∨Q j)
    · have hh:=masked_hybrid_kernel_bound E T u v c hT hu hv hc hgap i j
      change ‖(if (P i∨Q i)∧(P j∨Q j) then avg (phase (E i-E j)) T else 0)-
        (if (P i∧P j)∨(Q i∧Q j∧E i=E j) then 1 else 0)‖≤a at hh
      rw [if_pos hret] at hh
      have he: ‖(p i:ℂ)*(p j:ℂ)*avg (phase (E i-E j)) T-
           (if (P i∧P j)∨(Q i∧Q j∧E i=E j) then (p i:ℂ)*(p j:ℂ) else 0)‖≤p i*p j*a := by
        have hcndi: (if (P i∧P j)∨(Q i∧Q j∧E i=E j) then (p i:ℂ)*(p j:ℂ) else 0)=
          (p i:ℂ)*(p j:ℂ)*(if (P i∧P j)∨(Q i∧Q j∧E i=E j) then 1 else 0):=by split_ifs <;> simp
        rw [hcndi,←mul_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (hp i),Real.norm_of_nonneg (hp j)]
        exact mul_le_mul_of_nonneg_left hh (mul_nonneg (hp _) (hp _))
      have ht: ‖(if (P i∧P j)∨(Q i∧Q j∧E i=E j) then (p i:ℂ)*(p j:ℂ) else 0)-
          (if P i∧P j then (p i:ℂ)*(p j:ℂ) else 0)‖≤
          (if E i=E j then p i*p j else 0) := by
        by_cases h:P i∧P j
        · simp [h]
          split_ifs <;> simp [mul_nonneg (hp i) (hp j)]
        · by_cases h':Q i∧Q j∧E i=E j
          · simp [h,h',h'.2.2,norm_mul,Complex.norm_real,abs_of_nonneg (hp i),abs_of_nonneg (hp j)]
          · simp [h,h']
            split_ifs <;> simp [mul_nonneg (hp i) (hp j)]
      calc
        _≤_:=norm_sub_le_norm_sub_add_norm_sub _ _ _
        _≤p i*p j*a+(if E i=E j then p i*p j else 0):=add_le_add he ht
        _=_:=by simp [q,hret.1,hret.2]
    · have hnot:¬(P i∧P j):=by tauto
      rw [if_neg hnot,sub_zero,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (hp i),Real.norm_of_nonneg (hp j)]
      have h:=mul_le_mul_of_nonneg_left (norm_filter_le_one (E i-E j) T hT) (mul_nonneg (hp i) (hp j))
      rw [mul_one] at h
      apply h.trans
      by_cases hi:P i∨Q i <;> by_cases hj:P j∨Q j <;>
        simp [q,hi,hj] at hret ⊢ <;>
        split_ifs <;> nlinarith [mul_nonneg (hp i) (hp j),mul_nonneg (mul_nonneg (hp i) (hp j)) ha]
  calc
    _≤∑ i,∑ j,(p i*p j*a+q i*p j+p i*q j+(if E i=E j then p i*p j else 0)):=by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun j _=>hpoint i j
    _=_:=by
      simp only [sum_add_distrib,←sum_mul,←mul_sum,hs,one_mul,mul_one]
      have hq:∑ i,q i=shellMass p E T u v:=by
        unfold q shellMass P Q
        apply sum_congr rfl
        intro i hi
        by_cases h:T*|E i|≤u <;> by_cases h':v≤T*|E i| <;> simp [h,h',not_lt_of_ge,lt_of_not_ge]
      rw [hq]
      unfold productCollision
      ring

variable {V:Type*} [Fintype V] [DecidableEq V]

theorem critical_scalarReturn (p E:V→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (hv:0<variance p (fun j=>Real.log |E j|)) (he:∀ i,p i≠0→E i≠0)
    (c γ:ℕ→ℝ) (hc:∀ n,0<c n) (hγ:∀ n,0<γ n) (s:ℝ)
    (hgap:∀ n (w v:Fin n→V), (∏ i,E (w i))≠(∏ i,E (v i))→
      γ n*max |c n*(∏ i,E (w i))| |c n*(∏ i,E (v i))|≤
        |c n*(∏ i,E (w i))-c n*(∏ i,E (v i))|)
    (hfast:Tendsto (fun n=>2/(γ n*Real.exp (Real.sqrt (Real.sqrt n)))) atTop (𝓝 0)):
    Tendsto (fun n=>scalarReturn (prob p) (fun w:Fin n→V=>c n*(∏ i,E (w i))) (criticalClock p E c s n))
      atTop (𝓝 (((gaussianReal 0 1 (Set.Iic (-s))).toReal^2:ℝ):ℂ)) := by
  let T:=criticalClock p E c s
  let u:ℕ→ℝ:=fun n=>Real.exp (-(Real.sqrt (Real.sqrt n)))
  let v:ℕ→ℝ:=fun n=>Real.exp (Real.sqrt (Real.sqrt n))
  let En (n:ℕ) (w:Fin n→V):ℝ:=c n*(∏ i,E (w i))
  have hslow:Tendsto (fun n=>slowMass (prob p) (En n) (T n) (u n)) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Iic (-s))).toReal)) := by
    apply (critical_slow_mass p E hp hs hv he c hc s).congr'
    exact Eventually.of_forall fun n=>by
      unfold slowMass En T u
      simp_rw [abs_mul,abs_of_pos (hc n),←mul_assoc]
  have hshell:Tendsto (fun n=>shellMass (prob p) (En n) (T n) (u n) (v n)) atTop (𝓝 0):=by
    apply (critical_shell_mass p E hp hs hv he c hc s).congr'
    exact Eventually.of_forall fun n=>by
      unfold shellMass En T u v
      simp_rw [abs_mul,abs_of_pos (hc n),←mul_assoc]
  have hcol:Tendsto (fun n=>productCollision (prob p) (En n)) atTop (𝓝 0) := by
    apply (product_collision_zero p E hp hs hv he).congr'
    exact Eventually.of_forall fun n=>by
      unfold productCollision En
      simp_rw [mul_right_inj' (hc n).ne']
  have hu:Tendsto u atTop (𝓝 0):=by
    unfold u
    simp_rw [Real.exp_neg]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
  have hmax:=((hu.const_mul 2).max hfast)
  simp only [mul_zero,max_self] at hmax
  have herr: Tendsto (fun n=>max (2*u n) (2/(γ n*v n))+2*shellMass (prob p) (En n) (T n) (u n) (v n)+productCollision (prob p) (En n))
       atTop (𝓝 0):=by simpa using (hmax.add (hshell.const_mul 2)).add hcol
  have hnorm: Tendsto (fun n=>‖scalarReturn (prob p) (En n) (T n)-(slowMass (prob p) (En n) (T n) (u n)^2:ℝ)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>norm_nonneg _) _ herr
    intro n
    apply scalarReturn_error _ _ (fun _=>prob_nonneg p hp _)
    · unfold prob
      rw [←Fintype.prod_sum (fun (_:Fin n) i=>p i)]
      simp [hs]
    · exact Real.exp_pos _
    · exact (Real.exp_pos _).le
    · exact Real.exp_pos _
    · exact hγ n
    · intro w v hh
      exact hgap n w v (fun he=>hh (by unfold En; rw [he]))
  have hdiff:=tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsum:=hdiff.add (hslow.pow 2).ofReal
  simp only [zero_add] at hsum
  exact hsum.congr (fun n=>sub_add_cancel _ _)

section Physical
open FractalPhysical FractalSpectral FractalProduct FractalRankReturn FractalPhaseRigidity
open scoped Matrix

def physicalWeights (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V):V→ℝ :=
  fun i=>Complex.normSq ((specBasis B hB:Matrix V V ℂ) x i)

theorem physicalWeights_sum (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V):
    ∑ i,physicalWeights B hB x i=1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  let U:=specBasis B hB
  have h:=congrArg (fun M:Matrix V V ℂ=>M x x) (Units.mul_inv U)
  simp only [Matrix.one_apply,if_pos rfl] at h
  rw [Matrix.mul_apply] at h
  simp_rw [show ∀ i,(↑U⁻¹:Matrix V V ℂ) i x=conj ((U:Matrix V V ℂ) x i) from fun i=>rfl,Complex.mul_conj] at h
  exact h

theorem scaled_phase (g c t:ℝ):phase (g-1) (c*t)=phase (c*g) t*phase (-c) t := by
  rw [phase_add]
  unfold phase
  congr 1
  push_cast
  ring

theorem physical_scalarReturn (B:Matrix V V ℂ) (hB:B.IsHermitian) (x:V)
    {K:Type*} [Fintype K] (c T:ℝ):
    avg (fun t=>(Complex.normSq (CyclePilotMatrix.evolution (strongAdj (K:=K) B) (c*t)
      (fun _=>x) (fun _=>x)):ℂ)) T =
      scalarReturn (prob (physicalWeights B hB x)) (fun w:K→V=>c*(∏ i,hB.eigenvalues (w i))) T := by
  unfold scalarReturn
  congr 1
  funext t
  rw [physical_amp B (specBasis B hB) hB.eigenvalues (spec_decomposition B hB)]
  have hcoeff (w:K→V): ampCoeff (specBasis B hB) (fun i:K=>x) (fun _=>x) w=
      (prob (physicalWeights B hB x) w:ℂ) := by
    unfold ampCoeff prob physicalWeights
    simp only [←Finset.prod_mul_distrib,Complex.ofReal_prod]
    apply prod_congr rfl
    intro i hi
    rw [show (↑(specBasis B hB)⁻¹:Matrix V V ℂ) (w i) x =
       conj ((specBasis B hB:Matrix V V ℂ) x (w i)) from rfl,Complex.mul_conj]
  simp only [amplitude,hcoeff,FractalPhysical.energy,scaled_phase,←mul_assoc,←sum_mul,←Complex.sq_norm]
  rw [norm_mul,phase_norm,mul_one]

end Physical
#print axioms physicalWeights_sum
#print axioms scaled_phase
#print axioms physical_scalarReturn
#print axioms critical_scalarReturn
#print axioms scalarReturn_error
end FractalTimeCLT
