import FractalTypes
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Elementary finite Shannon identities: entropy normalization bound,
tensorization and exact uniform-within-histogram decomposition. -/
noncomputable section
open Finset Classical
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace FractalEntropyFinite
open FractalEmpirical FractalTypes
variable {W V:Type*} [Fintype W] [Fintype V] [DecidableEq V]

def entropy (p:W→ℝ) : ℝ := ∑ w,Real.negMulLog (p w)

theorem entropy_nonneg (p:W→ℝ) (hp:∀ w,0≤p w) (hp1:∀ w,p w≤1) :
    0≤entropy p :=
  sum_nonneg fun w _=>Real.negMulLog_nonneg (hp w) (hp1 w)

theorem entropy_scale (p:W→ℝ) (c:ℝ) :
    entropy (fun w=>c*p w)=(∑ w,p w)*Real.negMulLog c+c*entropy p := by
  unfold entropy
  simp_rw [Real.negMulLog_mul,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]

theorem entropy_le_log_card [Nonempty W] (p:W→ℝ) (hp:∀ w,0≤p w) (hs:∑ w,p w=1) :
    entropy p≤Real.log (Fintype.card W:ℝ) := by
  let c:ℝ:=Fintype.card W
  have hc:0<c:=by dsimp [c]; exact_mod_cast Fintype.card_pos
  have h : entropy (fun w=>c*p w)≤0 := by
    unfold entropy
    calc
      _≤∑ w:W,(1-c*p w):=sum_le_sum fun w _=>Real.negMulLog_le_one_sub_self (mul_nonneg hc.le (hp w))
      _=0:=by rw [sum_sub_distrib,←Finset.mul_sum,hs]; simp [c]
  rw [entropy_scale,hs,one_mul,Real.negMulLog_def] at h
  exact le_of_not_gt (fun hgt=>by have hh:=mul_lt_mul_of_pos_left hgt hc; linarith)

theorem entropy_subprob_bound [Nonempty W] (p:W→ℝ) (hp:∀ w,0≤p w) :
    entropy p≤Real.negMulLog (∑ w,p w)+(∑ w,p w)*Real.log (Fintype.card W:ℝ) := by
  let s:=∑ w,p w
  have hs:0≤s:=sum_nonneg fun w _=>hp w
  rcases lt_or_eq_of_le hs with h|h
  · let q:W→ℝ:=fun w=>p w/s
    have hq:∀ w,0≤q w:=fun w=>div_nonneg (hp w) h.le
    have hq1:∑ w,q w=1:=by unfold q; rw [←Finset.sum_div,div_self h.ne']
    have he:p=fun w=>s*q w:=by funext w; dsimp [q]; field_simp
    have hh:=entropy_le_log_card q hq hq1
    calc
      _=entropy (fun w=>s*q w):=congrArg entropy he
      _=Real.negMulLog s+s*entropy q:=by rw [entropy_scale,hq1,one_mul]
      _≤_:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hs)
  · have hz:∀ w,p w=0:=fun w=>(Finset.sum_eq_zero_iff_of_nonneg (fun w _=>hp w)).mp h.symm w (mem_univ w)
    simp [entropy,hz]

theorem entropy_product_two {A B:Type*} [Fintype A] [Fintype B] (p:A→ℝ) (q:B→ℝ)
    (hp:∑ a,p a=1) (hq:∑ b,q b=1) :
    entropy (fun z:A×B=>p z.1*q z.2)=entropy p+entropy q := by
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hq,one_mul]
  rw [←Finset.sum_mul,hp,one_mul]

theorem entropy_reindex {A B:Type*} [Fintype A] [Fintype B] (e:A≃B) (p:B→ℝ) :
    entropy (p∘e)=entropy p :=
  e.sum_comp (fun b=>Real.negMulLog (p b))

theorem entropy_product (p:V→ℝ) (hs:∑ v,p v=1) (n:ℕ) :
    entropy (prob (K:=Fin n) p)=n*entropy p := by
  induction n with
  | zero => simp [entropy,prob]
  | succ n ih =>
    let e:=Fin.consEquiv (fun _:Fin (n+1)=>V)
    have he : prob (K:=Fin (n+1)) p ∘ e = fun z:V×(Fin n→V)=>p z.1*prob p z.2 := by
      funext z
      simp [e,prob,Fin.prod_univ_succ,Function.comp_def]
    have hp : ∑ y:Fin n→V,prob p y=1:=by
      have hi : @Pi.instFintype (Fin n) (fun _=>V) (fun a b=>propDecidable (a=b))
        inferInstance (fun _=>inferInstance) =
        @Pi.instFintype (Fin n) (fun _=>V) (instDecidableEqFin n)
        inferInstance (fun _=>inferInstance) := Subsingleton.elim _ _
      rw [←hi]
      simpa [FractalEmpirical.expect] using expect_one (K:=Fin n) p hs
    calc
      _=entropy (prob (K:=Fin (n+1)) p ∘ e):=(entropy_reindex e _).symm
      _=entropy p+entropy (prob (K:=Fin n) p):=by rw [he,entropy_product_two p _ hs hp]
      _=_:=by rw [ih]; push_cast; ring

def typeMass {n:ℕ} (q:(Fin n→V)→ℝ) (t:V→Fin (n+1)) : ℝ :=
   ∑ w∈univ.filter (fun w=>histogram w=t),q w

def typeSize {n:ℕ} (t:V→Fin (n+1)) : ℕ :=
   (univ.filter (fun w:Fin n→V=>histogram w=t)).card

theorem typeMass_sum {n:ℕ} (q:(Fin n→V)→ℝ) :
    ∑ t,typeMass q t=∑ w,q w :=
  Finset.sum_fiberwise univ histogram q

theorem typeMass_nonneg {n:ℕ} (q:(Fin n→V)→ℝ) (hq:∀ w,0≤q w) (t:V→Fin (n+1)) :
    0≤typeMass q t:=sum_nonneg fun w _=>hq w

theorem entropy_fiber {n:ℕ} (q:(Fin n→V)→ℝ)
    (h:∀ y z,histogram y=histogram z→q y=q z) (t:V→Fin (n+1)) :
    (∑ w∈univ.filter (fun w:Fin n→V=>histogram w=t),Real.negMulLog (q w)) =
    Real.negMulLog (typeMass q t)+typeMass q t*Real.log (typeSize t:ℝ) := by
  let S:Finset (Fin n→V):=univ.filter fun w=>histogram w=t
  by_cases hn:S.Nonempty
  · obtain ⟨w,hw⟩:=hn
    have he (z:Fin n→V) (hz:z∈S):q z=q w :=
      h z w ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    have hm:typeMass q t=(typeSize t:ℝ)*q w := by
      change (∑ z∈S,q z)=(S.card:ℝ)*q w
      rw [Finset.sum_congr rfl he,sum_const,nsmul_eq_mul]
    have hE : (∑ z∈S,Real.negMulLog (q z))=(S.card:ℝ)*Real.negMulLog (q w) := by
      rw [Finset.sum_congr rfl (fun z hz=>congrArg Real.negMulLog (he z hz)),sum_const,nsmul_eq_mul]
    change (∑ z∈S,Real.negMulLog (q z))=_
    rw [hE,hm,Real.negMulLog_mul]
    unfold typeSize
    change (S.card:ℝ)*Real.negMulLog (q w)=q w*Real.negMulLog (S.card:ℝ)+
      (S.card:ℝ)*Real.negMulLog (q w)+(S.card:ℝ)*q w*Real.log (S.card:ℝ)
    rw [Real.negMulLog_def]
    ring
  · have hz:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    change (∑ z∈S,Real.negMulLog (q z))=Real.negMulLog (∑ z∈S,q z)+(∑ z∈S,q z)*Real.log (S.card:ℝ)
    rw [hz]
    simp

theorem entropy_type_split {n:ℕ} (q:(Fin n→V)→ℝ)
    (h:∀ y z,histogram y=histogram z→q y=q z) :
    entropy q=entropy (typeMass q)+∑ t:V→Fin (n+1),typeMass q t*Real.log (typeSize t:ℝ) := by
  unfold entropy
  rw [←Finset.sum_fiberwise univ histogram (fun w=>Real.negMulLog (q w))]
  simp_rw [entropy_fiber q h]
  rw [Finset.sum_add_distrib]

theorem type_entropy_bounds {n:ℕ} (q:(Fin n→V)→ℝ) (hq:∀ w,0≤q w) (hq1:∑ w,q w=1) :
    0≤entropy (typeMass q) ∧ entropy (typeMass q)≤(Fintype.card V:ℝ)*Real.log (n+1) := by
  let p:=typeMass q
  have hsum:∑ t,p t=1:=(typeMass_sum q).trans hq1
  have hp:∀ t,0≤p t:=typeMass_nonneg q hq
  have hpositive : ∀ t,p t≤1:=by
    intro t; rw [←hsum]
    exact Finset.single_le_sum (fun w _=>hp w) (mem_univ t)
  refine ⟨entropy_nonneg p hp hpositive,?_⟩
  have h:=entropy_le_log_card p hp hsum
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_fin,Finset.prod_const,card_univ,Nat.cast_pow,Real.log_pow] at h
  simpa [Nat.cast_add] using h

#print axioms entropy_nonneg
#print axioms entropy_scale
#print axioms entropy_le_log_card
#print axioms entropy_subprob_bound
#print axioms entropy_product_two
#print axioms entropy_reindex
#print axioms entropy_product
#print axioms typeMass_sum
#print axioms typeMass_nonneg
#print axioms entropy_fiber
#print axioms entropy_type_split
#print axioms type_entropy_bounds
end FractalEntropyFinite
