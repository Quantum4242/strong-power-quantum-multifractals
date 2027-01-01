import FractalGroupedOrbit

/-! Hermitian primitive spectral structure: L2 spectral domination,
followed by the absolute-vector comparison for nonnegative matrices. -/
noncomputable section
open Finset Classical Filter MeasureTheory
open scoped BigOperators Topology Matrix ComplexConjugate
namespace FractalPerron
open FractalSpectral FractalGroupedOrbit FractalBridge FractalRowLimit
variable {V:Type*} [Fintype V] [DecidableEq V]

def l2 (v:V→ℂ) : ℝ := ∑ i,Complex.normSq (v i)

theorem l2_cast (v:V→ℂ) : (l2 v:ℂ)=dotProduct (star v) v := by
  unfold l2 dotProduct
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]
  exact (Complex.mul_conj _).symm

theorem unitary_l2 (U:Matrix V V ℂ) (hU:Uᴴ*U=1) (v:V→ℂ) :
    l2 (U*ᵥv)=l2 v := by
  apply Complex.ofReal_injective
  rw [l2_cast,l2_cast,Matrix.star_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul,hU,Matrix.vecMul_one]

theorem spectral_l2_bound (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (R:ℝ) (hR:0≤R) (hmax:∀ j,|hB.eigenvalues j|≤R) (v:V→ℂ) :
    l2 (B*ᵥv)≤R^2*l2 v := by
  let U:=specBasis B hB
  have hstar : (↑U:Matrix V V ℂ)ᴴ=(↑U⁻¹:Matrix V V ℂ) := rfl
  have hstar' : (↑U⁻¹:Matrix V V ℂ)ᴴ=(↑U:Matrix V V ℂ) := by
    rw [←hstar,Matrix.conjTranspose_conjTranspose]
  have hu : (↑U:Matrix V V ℂ)ᴴ*(↑U:Matrix V V ℂ)=1 := by rw [hstar,Units.inv_mul]
  have hui : (↑U⁻¹:Matrix V V ℂ)ᴴ*(↑U⁻¹:Matrix V V ℂ)=1 := by rw [hstar',Units.mul_inv]
  have he : B*ᵥv=(↑U:Matrix V V ℂ)*ᵥ
      (Matrix.diagonal (fun i=>(hB.eigenvalues i:ℂ))*ᵥ((↑U⁻¹:Matrix V V ℂ)*ᵥv)) := by
    simp_rw [Matrix.mulVec_mulVec]
    rw [←mul_assoc]
    exact congrArg (fun M:Matrix V V ℂ=>M*ᵥv) (spec_decomposition B hB)
  rw [he,unitary_l2 _ hu]
  let w:V→ℂ:=(↑U⁻¹:Matrix V V ℂ)*ᵥv
  have hw:=unitary_l2 _ hui v
  change l2 (Matrix.diagonal (fun i=>(hB.eigenvalues i:ℂ))*ᵥw)≤R^2*l2 v
  rw [←hw]
  unfold l2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Matrix.mulVec_diagonal,Complex.normSq_mul,Complex.normSq_ofReal]
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  have hs := hmax i
  nlinarith [abs_nonneg (hB.eigenvalues i),sq_abs (hB.eigenvalues i)]

def absVec (v:V→ℂ) : V→ℂ := fun i=>(‖v i‖:ℂ)

theorem absVec_l2 (v:V→ℂ) : l2 (absVec v)=l2 v := by
  unfold l2 absVec
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.normSq_ofReal,←pow_two,Complex.sq_norm]

/-- At the spectral radius, taking coordinate magnitudes gives a genuine
positive-radius eigenvector, using only L2 domination and a triangle bound. -/
theorem absVec_eigen (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hpos:∀ i j,0≤(B i j).re) (hreal:∀ i j,(B i j).im=0)
    (R e:ℝ) (hR:0≤R) (hmax:∀ j,|hB.eigenvalues j|≤R) (he:|e|=R)
    (v:V→ℂ) (hv:B*ᵥv=(e:ℂ)•v) :
    B*ᵥabsVec v=(R:ℂ)•absVec v := by
  let c:V→ℝ:=fun i=>∑ j,(B i j).re*‖v j‖
  have hc (i:V) : 0≤c i := Finset.sum_nonneg (fun j _=>mul_nonneg (hpos i j) (norm_nonneg _))
  have hBreal (i j:V) : B i j=((B i j).re:ℂ) := by
    apply Complex.ext <;> simp [hreal]
  have hmul (i:V) : (B*ᵥabsVec v) i=(c i:ℂ) := by
    rw [Matrix.mulVec_apply,dotProduct,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change B i j*(‖v j‖:ℂ)=_
    rw [Complex.ofReal_mul]
    exact congrArg (fun z:ℂ=>z*(‖v j‖:ℂ)) (hBreal i j)
  have hle (i:V) : R*‖v i‖≤c i := by
    have hev:=congrFun hv i
    change (B*ᵥv) i=(e:ℂ)*v i at hev
    calc
      _ = ‖(B*ᵥv) i‖ := by rw [hev,norm_mul,Complex.norm_real,Real.norm_eq_abs,he]
      _ ≤ ∑ j,‖B i j*v j‖ := by rw [Matrix.mulVec_apply,dotProduct]; exact norm_sum_le _ _
      _ = c i := by
        unfold c
        apply Finset.sum_congr rfl
        intro j hj
        rw [norm_mul,hBreal i j,Complex.norm_real,Real.norm_of_nonneg (hpos i j),Complex.ofReal_re]
  have hb:=spectral_l2_bound B hB R hR hmax (absVec v)
  rw [absVec_l2] at hb
  unfold l2 at hb
  simp_rw [hmul,Complex.normSq_ofReal,←pow_two,←Complex.sq_norm,Finset.mul_sum] at hb
  have hdiff (i:V) : 0≤c i^2-R^2*‖v i‖^2 := by
    have hi:=hle i
    nlinarith [hc i,mul_nonneg hR (norm_nonneg (v i))]
  have hz : ∑ i,(c i^2-R^2*‖v i‖^2)=0 := by
    apply le_antisymm _ (Finset.sum_nonneg (fun i _=>hdiff i))
    rw [Finset.sum_sub_distrib]
    exact sub_nonpos.mpr hb
  have heq (i:V) : c i=R*‖v i‖ := by
    have hzero: c i^2-R^2*‖v i‖^2=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hdiff i)).mp hz i (mem_univ i)
    nlinarith [hc i,mul_nonneg hR (norm_nonneg (v i))]
  funext i
  rw [hmul,heq,Complex.ofReal_mul]
  rfl

/-- Reachability is represented by closure of any vertex predicate along
positive entries. It will be instantiated by ordinary graph walks. -/
def irreducible (B:Matrix V V ℂ) : Prop :=
  ∀ P:V→Prop,(∀ i j,P i→0<(B i j).re→P j)→∀ i j,P i→P j

theorem absVec_full_support (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hpos:∀ i j,0≤(B i j).re) (hreal:∀ i j,(B i j).im=0)
    (hconn:irreducible B) (R e:ℝ) (hR:0≤R)
    (hmax:∀ j,|hB.eigenvalues j|≤R) (he:|e|=R)
    (v:V→ℂ) (hv:B*ᵥv=(e:ℂ)•v) (hv0:v≠0) :
    ∀ i,v i≠0 := by
  have habs:=absVec_eigen B hB hpos hreal R e hR hmax he v hv
  have hsum (i:V) : (∑ j,(B i j).re*‖v j‖)=R*‖v i‖ := by
    have hh:=congrArg Complex.re (congrFun habs i)
    change (∑ j,B i j* (‖v j‖:ℂ)).re = ((R:ℂ)*(‖v i‖:ℂ)).re at hh
    simpa [Complex.re_sum,Complex.mul_re] using hh
  intro i hi
  apply hv0
  funext j
  apply hconn (fun j=>v j=0) _ i j hi
  intro a b ha hb
  have hz:=hsum a
  rw [ha,norm_zero,mul_zero] at hz
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>
      mul_nonneg (hpos a j) (norm_nonneg (v j)))).mp hz b (mem_univ b)
  exact norm_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (ne_of_gt hb))

theorem radius_eigen_positive (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hpos:∀ i j,0≤(B i j).re) (hreal:∀ i j,(B i j).im=0)
    (hdiag:∀ i,0<(B i i).re) (R e:ℝ) (hR:0≤R)
    (hmax:∀ j,|hB.eigenvalues j|≤R) (he:|e|=R)
    (v:V→ℂ) (hv:B*ᵥv=(e:ℂ)•v) (hv0:v≠0) : e=R := by
  by_cases hen:0≤e
  · rwa [abs_of_nonneg hen] at he
  have he' : e<0 := lt_of_not_ge hen
  obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by
    by_contra! h
    exact hv0 (funext h)
  have habs:=absVec_eigen B hB hpos hreal R e hR hmax he v hv
  have hd (j k:V) : B j k=((B j k).re:ℂ) := by
    apply Complex.ext <;> simp [hreal]
  have hsum:=congrArg Complex.re (congrFun habs i)
  change (∑ j,B i j*(‖v j‖:ℂ)).re=((R:ℂ)*(‖v i‖:ℂ)).re at hsum
  have hsum' : (∑ j,(B i j).re*‖v j‖)=R*‖v i‖ := by
    simpa [Complex.re_sum,Complex.mul_re] using hsum
  have hrow:=congrFun hv i
  change (∑ j,B i j*v j)=(e:ℂ)*v i at hrow
  rw [←Finset.sum_erase_add _ _ (mem_univ i),hd i i] at hrow
  rw [←Finset.sum_erase_add _ _ (mem_univ i)] at hsum'
  have hsep : ∑ j∈univ.erase i,B i j*v j=((e-(B i i).re:ℝ):ℂ)*v i := by
    push_cast
    rw [sub_mul,←hrow]
    ring
  have htriangle:=norm_sum_le (univ.erase i) (fun j=>B i j*v j)
  rw [hsep,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (by linarith [hdiag i] : e-(B i i).re<0)] at htriangle
  have hrhs : (∑ j∈univ.erase i,‖B i j*v j‖)=∑ j∈univ.erase i,(B i j).re*‖v j‖ := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [norm_mul,hd i j,Complex.norm_real,Real.norm_of_nonneg (hpos i j),Complex.ofReal_re]
  rw [hrhs] at htriangle
  rw [abs_of_neg he'] at he
  have hprod:=mul_pos (hdiag i) (norm_pos_iff.mpr hi)
  rw [←he] at hsum'
  exfalso
  nlinarith [hsum',htriangle]

theorem canonical_eigen_col (B:Matrix V V ℂ) (hB:B.IsHermitian) (a:V) :
    B*ᵥ(fun i=>(specBasis B hB:Matrix V V ℂ) i a) =
      (hB.eigenvalues a:ℂ)•(fun i=>(specBasis B hB:Matrix V V ℂ) i a) :=
  hB.mulVec_eigenvectorBasis a

theorem canonical_col_ne_zero (B:Matrix V V ℂ) (hB:B.IsHermitian) (a:V) :
    (fun i=>(specBasis B hB:Matrix V V ℂ) i a)≠0 := by
  have h := hB.eigenvectorBasis.orthonormal.1 a
  intro he
  have hn : hB.eigenvectorBasis a=0 := by
    ext i
    exact congrFun he i
  rw [hn,norm_zero] at h
  norm_num at h


/-- Radius eigencolumns cannot be distinct: their linear combination
vanishing at one coordinate would be a nonzero radius eigenvector. -/
theorem radius_unique (B:Matrix V V ℂ) (hB:B.IsHermitian)
    (hpos:∀ i j,0≤(B i j).re) (hreal:∀ i j,(B i j).im=0)
    (hdiag:∀ i,0<(B i i).re) (hconn:irreducible B) (R:ℝ)
    (hR:0≤R) (hmax:∀ j,|hB.eigenvalues j|≤R) (a b:V)
    (ha:|hB.eigenvalues a|=R) (hb:|hB.eigenvalues b|=R) : a=b := by
  by_contra hab
  let U:=specBasis B hB
  let u:V→ℂ:=fun i=>(U:Matrix V V ℂ) i a
  let v:V→ℂ:=fun i=>(U:Matrix V V ℂ) i b
  have hu0:u≠0 := canonical_col_ne_zero B hB a
  have hv0:v≠0 := canonical_col_ne_zero B hB b
  have hu:=canonical_eigen_col B hB a
  have hv:=canonical_eigen_col B hB b
  have hea:=radius_eigen_positive B hB hpos hreal hdiag R _ hR hmax ha u hu hu0
  have heb:=radius_eigen_positive B hB hpos hreal hdiag R _ hR hmax hb v hv hv0
  have hxu:=absVec_full_support B hB hpos hreal hconn R _ hR hmax ha u hu hu0 a
  have hxv:=absVec_full_support B hB hpos hreal hconn R _ hR hmax hb v hv hv0 a
  let w:V→ℂ:=v a•u-u a•v
  have hw : B*ᵥw=(R:ℂ)•w := by
    have hu' : B*ᵥu=(R:ℂ)•u := by simpa only [hea] using hu
    have hv' : B*ᵥv=(R:ℂ)•v := by simpa only [heb] using hv
    unfold w
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,hu',hv',smul_sub]
    simp only [smul_smul,mul_comm]
  have hwa:w a=0 := by
    change v a*u a-u a*v a=0
    ring
  have hcol (j:V) : (↑U⁻¹:Matrix V V ℂ)*ᵥ(fun i=>(U:Matrix V V ℂ) i j)=Pi.single j 1 := by
    change (↑U⁻¹:Matrix V V ℂ)*ᵥ(Matrix.col (↑U:Matrix V V ℂ) j)=_
    rw [←Matrix.mulVec_single_one,Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  have hw0:w≠0 := by
    intro hzero
    have he:=congrArg (fun z:V→ℂ=>(↑U⁻¹:Matrix V V ℂ)*ᵥz) hzero
    have hh : (↑U⁻¹:Matrix V V ℂ)*ᵥw=v a•Pi.single a 1-u a•Pi.single b 1 := by
      unfold w
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,hcol,hcol]
    rw [Matrix.mulVec_zero,hh] at he
    have hz:=congrFun he a
    simp [Pi.single_apply,hab,smul_eq_mul] at hz
    exact hxv hz
  exact (absVec_full_support B hB hpos hreal hconn R R hR hmax
    (abs_of_nonneg hR) w hw hw0 a) hwa

theorem primitive_mode (B:Matrix V V ℂ) (hB:B.IsHermitian) [Nonempty V]
    (hpos:∀ i j,0≤(B i j).re) (hreal:∀ i j,(B i j).im=0)
    (hdiag:∀ i,0<(B i i).re) (hconn:irreducible B) :
    ∃ a,hB.eigenvalues a≠0 ∧
      (∀ b,hB.eigenvalues b≠0→label hB.eigenvalues b=label hB.eigenvalues a→b=a) ∧
      (∀ x y,baseCoeff (specBasis B hB) x y a≠0) := by
  obtain ⟨a,ha,hmax⟩:=Finset.exists_max_image (univ:Finset V)
    (fun j=>|hB.eigenvalues j|) univ_nonempty
  let R:=|hB.eigenvalues a|
  have hR:0≤R:=abs_nonneg _
  have hbound (j:V) : |hB.eigenvalues j|≤R := hmax j (mem_univ j)
  have ha0:hB.eigenvalues a≠0 := by
    intro hz
    have hzero : hB.eigenvalues=0 := by
      funext j
      have hh:=hbound j
      simp [R,hz,abs_nonpos_iff] at hh
      exact hh
    have hB0:=hB.eigenvalues_eq_zero_iff.mp hzero
    have h:=hdiag a
    rw [hB0] at h
    simp at h
  refine ⟨a,ha0,?_,?_⟩
  · intro b hb hl
    have hlogs:=congrArg Subtype.val hl
    change Real.log (hB.eigenvalues b)=Real.log (hB.eigenvalues a) at hlogs
    have habs : |hB.eigenvalues b|=R := by
      apply Real.log_injOn_pos (abs_pos.mpr hb) (abs_pos.mpr ha0)
      change Real.log |hB.eigenvalues b|=Real.log |hB.eigenvalues a|
      rw [Real.log_abs,Real.log_abs]
      exact hlogs
    exact radius_unique B hB hpos hreal hdiag hconn R hR hbound b a habs rfl
  · intro x y
    have hf:=absVec_full_support B hB hpos hreal hconn R (hB.eigenvalues a) hR hbound rfl
      (fun i=>(specBasis B hB:Matrix V V ℂ) i a) (canonical_eigen_col B hB a)
      (canonical_col_ne_zero B hB a)
    unfold baseCoeff
    apply mul_ne_zero (hf x)
    have he : (↑(specBasis B hB)⁻¹:Matrix V V ℂ) a y =
         conj ((specBasis B hB:Matrix V V ℂ) y a) := rfl
    rw [he]
    exact (map_ne_zero _).mpr (hf y)


theorem ordinary_entry (G:SimpleGraph V) [DecidableRel G.Adj] (i j:V) :
    ((1:Matrix V V ℂ)+G.adjMatrix ℂ) i j =
       if i=j ∨ G.Adj i j then 1 else 0 := by
  by_cases hij:i=j
  · subst j; simp [Matrix.add_apply,SimpleGraph.adjMatrix,Matrix.one_apply]
  · simp [Matrix.add_apply,SimpleGraph.adjMatrix,Matrix.one_apply,hij]

theorem ordinary_irreducible (G:SimpleGraph V) [DecidableRel G.Adj]
    (hconn:∀ i j,Nonempty (G.Walk i j)) :
    irreducible ((1:Matrix V V ℂ)+G.adjMatrix ℂ) := by
  intro P hP i j hi
  obtain ⟨p⟩:=hconn i j
  have hwalk {a b:V} (p:G.Walk a b) : P a→P b := by
    induction p with
    | nil => exact id
    | cons hadj p ih =>
        intro h
        apply ih
        apply hP _ _ h
        rw [ordinary_entry G,if_pos (Or.inr hadj)]
        norm_num
  exact hwalk p hi

/-- End-to-end radius-mode existence for ordinary finite connected graphs
with the physical shifted adjacency B=I+A. The proof above is elementary
and does not assume any external Perron--Frobenius theorem. -/
theorem ordinary_primitive_mode (G:SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hconn:∀ i j,Nonempty (G.Walk i j)) :
    let B:Matrix V V ℂ:=1+G.adjMatrix ℂ
    let hB:=ordinary_base_hermitian G
    ∃ a,hB.eigenvalues a≠0 ∧
      (∀ b,hB.eigenvalues b≠0→label hB.eigenvalues b=label hB.eigenvalues a→b=a) ∧
      (∀ x y,baseCoeff (specBasis B hB) x y a≠0) := by
  dsimp only
  apply primitive_mode
  · intro i j; rw [ordinary_entry G]; split_ifs <;> norm_num
  · intro i j; rw [ordinary_entry G]; split_ifs <;> norm_num
  · intro i; rw [ordinary_entry G,if_pos (Or.inl rfl)]; norm_num
  · exact ordinary_irreducible G hconn

/-- For every ordinary connected nontrivial graph, repeated-start physical
Cesàro rows on its strong powers become maximally far in TV from the
uniform law. This theorem has no spectral hypothesis. -/
theorem ordinary_repeated_tv (G:SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hconn:∀ i j,Nonempty (G.Walk i j)) (x:V) :
    let B:Matrix V V ℂ:=1+G.adjMatrix ℂ
    let hB:=ordinary_base_hermitian G
    Tendsto (fun n:ℕ=>FractalMixtureLimit.totalVariation (K:=Fin (n+1))
       (row B hB (fun _=>x)) (FractalEmpirical.prob (fun _:V=>(Fintype.card V:ℝ)⁻¹)))
       atTop (𝓝 1) := by
  dsimp only
  obtain ⟨a,ha,hunique,hfull⟩:=ordinary_primitive_mode G hconn
  have hn : 1<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hn0 : (Fintype.card V:ℝ)≠0 := by linarith
  apply primitive_mode_repeated_tv _ _ x a ha hunique (hfull x)
  · obtain ⟨y,hy⟩:=exists_ne x
    exact ⟨y,Ne.symm hy⟩
  · intro y; positivity
  · simp [Finset.sum_const,hn0]
  · exact inv_lt_one_of_one_lt₀ hn


#print axioms l2_cast
#print axioms unitary_l2
#print axioms spectral_l2_bound
#print axioms absVec_l2
#print axioms absVec_eigen
#print axioms absVec_full_support
#print axioms radius_eigen_positive
#print axioms canonical_eigen_col
#print axioms canonical_col_ne_zero
#print axioms radius_unique
#print axioms primitive_mode
#print axioms ordinary_entry
#print axioms ordinary_irreducible
#print axioms ordinary_primitive_mode
#print axioms ordinary_repeated_tv
end FractalPerron
