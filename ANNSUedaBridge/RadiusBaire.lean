module

public import ANNSUedaBridge.RadiusNearby
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! # ANNS III.3.11. Baire's theorem with all boundary derivatives at once. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}


theorem exact_dense (hr : 0 < r) : Dense {d : space r | Exact d.1.1 r} := by
  have c : IsClosed (space r) := isClosed_closure
  let _ : IsCompletelyMetrizableSpace (space r) := c.isCompletelyMetrizableSpace
  let t (n : ℕ) := r + 1/((n:ℝ)+1)
  have b (n : ℕ) : r < t n := lt_add_of_pos_right _ (by positivity)
  have p : Dense (⋂ n : ℕ, lower r (t n)) :=
    dense_iInter_of_isOpen (fun n => lower_open _ (hr.trans (b n)))
      (fun n => lower_dense hr (b n))
  apply p.mono
  intro d hd
  refine ⟨space_available hr d.1 d.property,fun s hs w => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
  have l : t n < s := by unfold t; linarith
  exact mem_iInter.mp hd n (w.shrink (hr.trans (b n)) l.le)

end Stability
end
end ANNS.ChapterIII.Dynamics
