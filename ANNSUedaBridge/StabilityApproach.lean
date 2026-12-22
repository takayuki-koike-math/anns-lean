module

public import ANNSUedaBridge.StabilityTransport

/-! # ANNS III.3.11. Approach every strictly smaller radius by explicit parameters to the right. -/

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

/-- No Diophantine hypothesis is imposed on the initial angle. -/
theorem Available.approach (a : Available α r) (ht : 0 < t) (lt : t < r) :
    ∀ᶠ q in atTop, Available (rightAngle α q) t := by
  obtain ⟨h,w⟩ := a
  obtain ⟨s,hs,b⟩ := exists_between lt
  have c := ht.trans hs
  filter_upwards [w.return_map c b (div_pos ht c) ((div_lt_one c).mpr hs)] with q u
  obtain ⟨m,g,v,p,i⟩ := u
  exact w.transport c b ht m v p i

theorem Available.larger (a : Available α r) (ht : 0 < t) (lt : t < r)
    (hb : α < β) : ∃ γ, α < γ ∧ γ < β ∧ Available γ t := by
  obtain ⟨q,hq,h,j⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((right_tendsto α).eventually (gt_mem_nhds hb)).and (a.approach ht lt))).exists
  exact ⟨_,(right_bound α hq).1,h,j⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
