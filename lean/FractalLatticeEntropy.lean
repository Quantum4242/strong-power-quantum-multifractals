import FractalInformationBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Entropy on an integer lattice: a discrete Laplace reference law
gives the logarithmic variance scale without a local limit theorem. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace FractalLatticeEntropy
open FractalInformationBounds FractalEntropyFinite

def laplace (L:ℝ) (z:ℤ) : ℝ:=Real.exp (-|(z:ℝ)|/L)

theorem laplace_even (L:ℝ) : Function.Even (laplace L) := by
  intro z; simp [laplace,abs_neg]

theorem laplace_nat (L:ℝ) (n:ℕ) :
    laplace L (n:ℤ)=Real.exp (-1/L)^n := by
  rw [←Real.exp_nat_mul]
  simp only [laplace,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  congr 1
  ring

theorem laplace_summable (L:ℝ) (hL:0<L) : Summable (laplace L) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h:Summable (fun n:ℕ=>Real.exp (-1/L)^n):=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hL))
  constructor
  · simpa only [laplace_nat] using h
  · convert h using 1; funext n; rw [laplace_even L,laplace_nat]

theorem laplace_tsum_le (L:ℝ) (hL:0<L) : (∑' z:ℤ,laplace L z)≤1+2*L := by
  let a:=Real.exp (-1/L)
  have ha:0<a:=Real.exp_pos _
  have hlt:a<1:=Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hL)
  have he:Real.exp (1/L)*a=1:=by
    unfold a
    rw [←Real.exp_add,show (1/L:ℝ)+ -1/L=0 by ring,Real.exp_zero]
  have hb:a≤L*(1-a):=by
    have h:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/L)) ha.le
    rw [he] at h
    have h':=(mul_le_mul_of_nonneg_left h hL.le)
    have hr:L*((1/L+1)*a)= (L+1)*a:=by field_simp; ring
    rw [hr,mul_one] at h'
    linarith
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (laplace_even L) (laplace_summable L hL)]
  have hp : (∑' n:ℕ+,laplace L (n:ℤ)) = a*(1-a)⁻¹:=by
    rw [show (∑' n:ℕ+,laplace L (n:ℤ))=(∑' n:ℕ+,a^(n:ℕ)) by
      congr 1; funext n; exact laplace_nat L (n:ℕ)]
    rw [tsum_pnat_eq_tsum_succ]
    simp_rw [pow_succ',tsum_mul_left,tsum_geometric_of_lt_one ha.le hlt]
  rw [hp]
  simp only [laplace,Int.cast_zero,abs_zero,neg_zero,zero_div,Real.exp_zero,nsmul_eq_mul]
  have hh:a*(1-a)⁻¹≤L:=by
    rw [←div_eq_mul_inv,div_le_iff₀ (sub_pos.mpr hlt)]
    exact hb
  linarith

section Finite
variable {W:Type*} [Fintype W] {r:ℕ}

/-- A finite set of distinct integer labels has reference mass no larger
than the entire discrete Laplace law, independently of its diameter. -/
theorem scalar_partition_bound (L:ℝ) (hL:0<L) (z:W→ℤ)
    (hz:Function.Injective z) (c:ℤ) :
    (∑ i,laplace L (z i-c))≤1+2*L := by
  have h : Function.Injective (fun i=>z i-c):=fun i j h=>hz (sub_left_injective h)
  rw [←Finset.sum_image h.injOn]
  apply le_trans _ (laplace_tsum_le L hL)
  exact Summable.sum_le_tsum _ (fun i _=>(Real.exp_pos _).le) (laplace_summable L hL)

def latticeCost (z:W→Fin r→ℤ) (c:Fin r→ℤ) (L:ℝ) (i:W) : ℝ :=
  ∑ k, |((z i k-c k:ℤ):ℝ)|/L

/-- Product reference on r integer coordinates, including a sparse
joint support. Injectivity prevents counting identical points twice. -/
theorem lattice_partition_bound (L:ℝ) (hL:0<L) (z:W→Fin r→ℤ)
    (hz:Function.Injective z) (c:Fin r→ℤ) :
    partition (latticeCost z c L)≤(1+2*L)^r := by
  let A:Finset ℤ:=univ.image (fun u:W×Fin r=>z u.1 u.2)
  let Z:= {j:ℤ // j∈A}
  let e:W→(Fin r→Z):=fun i k=>⟨z i k,mem_image.mpr ⟨(i,k),mem_univ _,rfl⟩⟩
  have he:Function.Injective e:=by
    intro i j hij
    apply hz
    funext k
    exact congrArg Subtype.val (congrFun hij k)
  let f: (Fin r→Z)→ℝ:=fun u=>∏ k,laplace L ((u k).1-c k)
  have hf:∀ u,0≤f u:=fun u=>prod_nonneg fun k _=>(Real.exp_pos _).le
  have heq (i:W): Real.exp (-latticeCost z c L i)=f (e i):=by
    unfold latticeCost f e laplace
    rw [←sum_neg_distrib,Real.exp_sum]
    apply prod_congr rfl
    intro k hk; congr 1; ring
  unfold partition
  simp_rw [heq]
  rw [←Finset.sum_image he.injOn]
  calc
    _≤∑ u:Fin r→Z,f u:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _=>hf u)
    _=∏ k:Fin r,∑ j:Z,laplace L (j.1-c k):=by
      unfold f; exact (Fintype.prod_sum (fun k:Fin r=>fun j:Z=>laplace L (j.1-c k))).symm
    _≤∏ _k:Fin r, (1+2*L):=Finset.prod_le_prod₀ (fun k _=>sum_nonneg fun j _=>(Real.exp_pos _).le)
      (fun k _=>scalar_partition_bound L hL (fun j:Z=>j.1) Subtype.val_injective (c k))
    _=_:=by simp

/-- Exact finite Shannon bound from an injective integer-coordinate
representation: r log(1+2L) plus mean absolute coordinate deviation / L. -/
theorem lattice_entropy_upper [Nonempty W] (p:W→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (z:W→Fin r→ℤ) (hz:Function.Injective z) (c:Fin r→ℤ) (L:ℝ) (hL:0<L) :
    entropy p≤r*Real.log (1+2*L)+∑ i,p i*latticeCost z c L i := by
  have ha:=entropy_le_log_partition p (latticeCost z c L) hp hs
  have hb:=Real.log_le_log (partition_pos (latticeCost z c L))
    (lattice_partition_bound L hL z hz c)
  rw [Real.log_pow] at hb
  exact ha.trans (add_le_add_left hb _)

/-- Moment comparison, no interval concentration or density approximation. -/
theorem meanAbs_le_sqrt (p:W→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (f:W→ℝ) :
    ∑ i,p i*|f i| ≤ Real.sqrt (∑ i,p i*(f i)^2) := by
  have h:=sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s:=univ) (r:=fun i=>p i*|f i|) (f:=p) (g:=fun i=>p i*(f i)^2)
    (fun i _=>hp i) (fun i _=>mul_nonneg (hp i) (sq_nonneg _))
    (fun i _=>by rw [mul_pow,sq_abs]; ring_nf; exact le_rfl)
  rw [hs,one_mul] at h
  have hn:0≤∑ i,p i*|f i|:=sum_nonneg fun i _=>mul_nonneg (hp i) (abs_nonneg _)
  have hm:0≤∑ i,p i*(f i)^2:=sum_nonneg fun i _=>mul_nonneg (hp i) (sq_nonneg _)
  have hh:=Real.sq_sqrt hm
  nlinarith [Real.sqrt_nonneg (∑ i,p i*(f i)^2)]

theorem lattice_entropy_second_moment [Nonempty W] (p:W→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (z:W→Fin r→ℤ) (hz:Function.Injective z) (c:Fin r→ℤ) (L:ℝ) (hL:0<L)
    (M:ℝ) (hM:0≤M)
    (hvar:∀ k,∑ i,p i*(((z i k-c k:ℤ):ℝ)^2)≤M*L^2) :
    entropy p≤r*(Real.log (1+2*L)+Real.sqrt M) := by
  have hh:=lattice_entropy_upper p hp hs z hz c L hL
  have hcost : (∑ i,p i*latticeCost z c L i)≤r*Real.sqrt M:=by
    unfold latticeCost
    simp only [Finset.mul_sum,←mul_div_assoc]
    rw [sum_comm]
    calc
      _=∑ k:Fin r,(∑ i,p i*|((z i k-c k:ℤ):ℝ)|)/L:=by simp [Finset.sum_div]
      _≤∑ k:Fin r,Real.sqrt M:=by
        apply sum_le_sum
        intro k hk
        apply (div_le_iff₀ hL).mpr
        have hb:=meanAbs_le_sqrt p hp hs (fun i=>((z i k-c k:ℤ):ℝ))
        have hv:=Real.sqrt_le_sqrt (hvar k)
        rw [Real.sqrt_mul hM,Real.sqrt_sq hL.le] at hv
        exact hb.trans hv
      _=_:=by simp
  linarith
end Finite


section Torsion
variable {W A:Type*} [Fintype W] [Fintype A] [Nonempty A] {r:ℕ}
/-- Finite torsion contributes a bounded multiplicative factor to the
partition function, not an extra growing lattice coordinate. -/
theorem finite_torsion_partition (L:ℝ) (hL:0<L) (z:W→Fin r→ℤ) (s:W→A)
    (hz:Function.Injective (fun i=>(s i,z i))) (c:Fin r→ℤ) :
    partition (latticeCost z c L)≤ (Fintype.card A:ℝ)*(1+2*L)^r := by
  let B:Finset ℤ:=univ.image (fun u:W×Fin r=>z u.1 u.2)
  let Z:= {j:ℤ // j∈B}
  let e:W→A×(Fin r→Z):=fun i=> (s i,fun k=>⟨z i k,mem_image.mpr ⟨(i,k),mem_univ _,rfl⟩⟩)
  have he:Function.Injective e:=by
    intro i j hij
    apply hz
    have hsj:s i=s j:=congrArg Prod.fst hij
    apply Prod.ext hsj
    funext k
    exact congrArg Subtype.val (congrFun (congrArg Prod.snd hij) k)
  let f: (Fin r→Z)→ℝ:=fun u=>∏ k,laplace L ((u k).1-c k)
  have hf:∀ u,0≤f u:=fun u=>prod_nonneg fun k _=>(Real.exp_pos _).le
  have heq (i:W): Real.exp (-latticeCost z c L i)=f (e i).2:=by
    unfold latticeCost f e laplace
    rw [←sum_neg_distrib,Real.exp_sum]
    apply prod_congr rfl
    intro k hk; congr 1; ring
  unfold partition
  simp_rw [heq]
  rw [←Finset.sum_image (f:=fun u:A×(Fin r→Z)=>f u.2) he.injOn]
  calc
    _≤∑ u:A×(Fin r→Z),f u.2:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _=>hf u.2)
    _=(Fintype.card A:ℝ)*(∑ u:Fin r→Z,f u):=by rw [Fintype.sum_prod_type]; simp
    _≤(Fintype.card A:ℝ)*(1+2*L)^r:=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _=∏ k:Fin r,∑ j:Z,laplace L (j.1-c k):=(Fintype.prod_sum (fun k:Fin r=>fun j:Z=>laplace L (j.1-c k))).symm
        _≤∏ _k:Fin r,(1+2*L):=Finset.prod_le_prod₀ (fun k _=>sum_nonneg fun j _=>(Real.exp_pos _).le)
          (fun k _=>scalar_partition_bound L hL (fun j:Z=>j.1) Subtype.val_injective (c k))
        _=_:=by simp

/-- Uniform finite-depth entropy scale. For a lattice distribution with
bounded torsion and coordinate second moments at most M(n+1), entropy
is at most (r/2) log(n+1) plus an explicit constant independent of n. -/
theorem finite_torsion_log_scale [Nonempty W] (p:W→ℝ) (hp:∀ i,0≤p i) (hs:∑ i,p i=1)
    (z:W→Fin r→ℤ) (s:W→A) (hz:Function.Injective (fun i=>(s i,z i)))
    (c:Fin r→ℤ) (n:ℕ) (M:ℝ) (hM:0≤M)
    (hvar:∀ k,∑ i,p i*(((z i k-c k:ℤ):ℝ)^2)≤M*(n+1)) :
    entropy p≤(r:ℝ)/2*Real.log (n+1)+Real.log (Fintype.card A:ℝ)+
      r*(Real.log 3+Real.sqrt M) := by
  let N:ℝ:=n+1
  let L:=Real.sqrt N
  have hN:1≤N:=by
    dsimp [N]
    have hn:0≤(n:ℝ):=Nat.cast_nonneg _
    linarith
  have hNp:0<N:=by linarith
  have hL:0<L:=Real.sqrt_pos.2 hNp
  have hL1:1≤L:=by
    have :=Real.sqrt_le_sqrt hN
    simpa [L] using this
  have hLs:L^2=N:=Real.sq_sqrt hNp.le
  have hcard:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
  have hpart:=Real.log_le_log (partition_pos (latticeCost z c L))
    (finite_torsion_partition L hL z s hz c)
  rw [Real.log_mul hcard.ne' (pow_ne_zero _ (by positivity : (1+2*L:ℝ)≠0)),Real.log_pow] at hpart
  have hlog : Real.log (1+2*L)≤Real.log 3+Real.log N/2:=by
    calc
      _≤Real.log (3*L):=Real.log_le_log (by positivity) (by linarith)
      _=_:=by rw [Real.log_mul (by norm_num) hL.ne',show Real.log L=Real.log N/2 from Real.log_sqrt hNp.le]
  have ha:=entropy_le_log_partition p (latticeCost z c L) hp hs
  have hcost : (∑ i,p i*latticeCost z c L i)≤r*Real.sqrt M:=by
    unfold latticeCost
    simp only [Finset.mul_sum,←mul_div_assoc]
    rw [sum_comm]
    calc
      _=∑ k:Fin r,(∑ i,p i*|((z i k-c k:ℤ):ℝ)|)/L:=by simp [Finset.sum_div]
      _≤∑ k:Fin r,Real.sqrt M:=by
        apply sum_le_sum
        intro k hk
        apply (div_le_iff₀ hL).mpr
        have hb:=meanAbs_le_sqrt p hp hs (fun i=>((z i k-c k:ℤ):ℝ))
        have hv:=Real.sqrt_le_sqrt (hvar k)
        change _≤Real.sqrt (M*N) at hv
        rw [Real.sqrt_mul hM] at hv
        exact hb.trans hv
      _=_:=by simp
  have hrl:=mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r)
  change entropy p≤(r:ℝ)/2*Real.log N+Real.log (Fintype.card A:ℝ)+
      r*(Real.log 3+Real.sqrt M)
  linarith

section ActualDensity
open FractalDensitySpectrum
variable {S:Type*} [Fintype S] [DecidableEq S] [DecidableEq W] [Nonempty W]
/-- Logarithmic von Neumann entropy upper bound for the genuine
energy-grouped dephased state, conditional only on an injective signed
lattice labeling and its coordinate second-moment bound. -/
theorem dephase_lattice_log_scale (E:S→W) (a:S→ℂ)
    (ha:∑ i,Complex.normSq (a i)=1)
    (z:W→Fin r→ℤ) (s:W→A) (hz:Function.Injective (fun i=>(s i,z i)))
    (c:Fin r→ℤ) (n:ℕ) (M:ℝ) (hM:0≤M)
    (hvar:∀ k,∑ i,groupMass E a i*(((z i k-c k:ℤ):ℝ)^2)≤M*(n+1)) :
    spectralEntropy (dephaseDensity E a) (density_hermitian E a) ≤
      (r:ℝ)/2*Real.log (n+1)+Real.log (Fintype.card A:ℝ)+
      r*(Real.log 3+Real.sqrt M) := by
  rw [dephase_entropy]
  exact finite_torsion_log_scale _ (groupMass_nonneg E a) ((groupMass_sum E a).trans ha) z s hz c n M hM hvar
end ActualDensity
end Torsion

#print axioms laplace_summable
#print axioms laplace_tsum_le
#print axioms scalar_partition_bound
#print axioms lattice_partition_bound
#print axioms lattice_entropy_upper
#print axioms meanAbs_le_sqrt
#print axioms lattice_entropy_second_moment
#print axioms finite_torsion_partition
#print axioms finite_torsion_log_scale
#print axioms dephase_lattice_log_scale
end FractalLatticeEntropy
