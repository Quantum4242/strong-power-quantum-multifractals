import FractalSymbolicUpperEndpoint
import FractalCylinderMeasure

/-! The symbolic metric upper bound now applies to the actual C4
infinite probability measure and the two matching graph families. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set FractalSwitch FractalAllStarts
open scoped Topology ENNReal
namespace FractalCylinder
local instance : MetricSpace Words := symbolicMetric

def rangeEquiv (n:ℕ) : Fin n ≃ ↥(range n) :=
  ⟨fun j=>⟨j.val,mem_range.mpr j.isLt⟩,fun j=>⟨j.val,mem_range.mp j.2⟩,
    fun _=>rfl,fun _=>rfl⟩

theorem actual_wordCyl_mass (a:Fin 4) (n:ℕ) (w:Word n) :
    infinitePhysical a (wordCyl w)=ENNReal.ofReal (P (fun _=>a) w) := by
  let e:=rangeEquiv n
  have h : wordCyl w=MeasureTheory.cylinder (α:=fun _:ℕ=>Fin 4) (range n) {w∘e.symm} := by
    ext x
    change wordPrefix n x=w ↔ (range n).restrict x=w∘e.symm
    constructor
    · intro h
      funext j
      exact congrFun h (e.symm j)
    · intro h
      funext j
      exact congrFun h (e j)
  rw [h,infinite_cylinder_mass]
  congr 1
  exact row_reindex base base_herm e.symm (fun _=>a) w

def physicalWords (a:Fin 4) (n:ℕ) (w:Word n) : ℝ := P (fun _=>a) w

lemma physicalWords_mass (a:Fin 4) (n:ℕ) : (∑ w:Word n,physicalWords a n w)=1 := by
  unfold physicalWords
  have h:=P_sum (K:=Fin n) (fun _=>a)
  have hh : (@Pi.instFintype (Fin n) (fun _=>Fin 4) (fun a b=>Classical.propDecidable (a=b)) (Fin.fintype n) (fun _=>Fin.fintype 4))=
      (@Pi.instFintype (Fin n) (fun _=>Fin 4) (instDecidableEqFin n) (Fin.fintype n) (fun _=>Fin.fintype 4)) :=
      Subsingleton.elim _ _
  rw [hh] at h
  exact h

theorem actual_level_upper (a:Fin 4) (q:ℝ) (hq:0≤q) :
    dimH (levelSet (physicalWords a) q)≤ENNReal.ofReal q :=
  levelSet_dim_upper _ (fun _ w=>P_positive _ w) (physicalWords_mass a) q hq

def switchedLevel (a:Fin 4) (d:(n:ℕ)→Fin (n+1)→Bool) (q:ℝ) : Set Words :=
  {x|Tendsto (fun n=>localRate n (Q (d n) (fun _=>a) (wordPrefix (n+1) x))) atTop (𝓝 q)}

theorem switchedLevel_eq (a:Fin 4) (d:(n:ℕ)→Fin (n+1)→Bool) (i:(n:ℕ)→Fin (n+1))
    (hd:∀ n j,j≠i n→d n j=false) (q:ℝ) :
    switchedLevel a d q=levelSet (physicalWords a) q := by
  ext x
  exact local_exponent_iff d i hd (fun _ _=>a) (fun n=>wordPrefix (n+1) x) q

theorem switched_level_upper (a:Fin 4) (d:(n:ℕ)→Fin (n+1)→Bool) (i:(n:ℕ)→Fin (n+1))
    (hd:∀ n j,j≠i n→d n j=false) (q:ℝ) (hq:0≤q) :
    dimH (switchedLevel a d q)≤ENNReal.ofReal q := by
  rw [switchedLevel_eq a d i hd q]
  exact actual_level_upper a q hq

#print axioms actual_wordCyl_mass
#print axioms actual_level_upper
#print axioms switchedLevel_eq
#print axioms switched_level_upper
end FractalCylinder
