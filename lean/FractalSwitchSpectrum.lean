import FractalSymbolicPhysical
import FractalLatentHausdorffEndpoint

/-! End-to-end T7 symbolic spectrum: the actual physical matching
families have the complete level-set Hausdorff spectrum of the
unperturbed walk. This includes endpoint attainment and exclusion
outside the interval; not merely normalized entropy transfer. -/
noncomputable section
open Classical Finset Filter MeasureTheory Set FractalSwitch FractalLatent
open scoped Topology ENNReal
namespace FractalCylinder
local instance : MetricSpace Words := symbolicMetric

theorem switched_hausdorff_spectrum (a:Fin 4) (d:(n:ℕ)→Fin (n+1)→Bool)
    (i:(n:ℕ)→Fin (n+1)) (hd:∀ n j,j≠i n→d n j=false)
    (q:ℝ) (hq:0≤q) (hq1:q≤1) :
    dimH (switchedLevel a d q)=ENNReal.ofReal q := by
  rw [switchedLevel_eq a d i hd q]
  exact physical_hausdorff_spectrum a q hq hq1

theorem switched_level_nonempty (a:Fin 4) (d:(n:ℕ)→Fin (n+1)→Bool)
    (i:(n:ℕ)→Fin (n+1)) (hd:∀ n j,j≠i n→d n j=false)
    (q:ℝ) (hq:0≤q) (hq1:q≤1) :
    (switchedLevel a d q).Nonempty := by
  rw [switchedLevel_eq a d i hd q]
  exact actual_level_nonempty a q hq hq1

theorem switched_level_outside_empty (a:Fin 4) (d:(n:ℕ)→Fin (n+1)→Bool)
    (i:(n:ℕ)→Fin (n+1)) (hd:∀ n j,j≠i n→d n j=false)
    (q:ℝ) (hq:¬(0≤q∧q≤1)) :
    switchedLevel a d q=∅ := by
  rw [switchedLevel_eq a d i hd q]
  exact physical_level_outside_empty a q hq

theorem even_odd_identical_spectrum (a:Fin 4) (q:ℝ) (hq:0≤q) (hq1:q≤1) :
    dimH (switchedLevel a (fun n=>plus (n+1)) q)=ENNReal.ofReal q ∧
    dimH (switchedLevel a (fun n=>minus n) q)=ENNReal.ofReal q := by
  constructor
  · exact switched_hausdorff_spectrum a _ (fun _=>0) (fun _ _ _=>rfl) q hq hq1
  · apply switched_hausdorff_spectrum a _ (fun _=>0) _ q hq hq1
    intro n j hj
    simp [minus,hj]

#print axioms switched_hausdorff_spectrum
#print axioms switched_level_nonempty
#print axioms switched_level_outside_empty
#print axioms even_odd_identical_spectrum
end FractalCylinder
