module

public import ANNSUedaBridge.StabilityWindow

/-! # ANNS III.3.11. Linearization in the unit parameter disk along the quadratic sequence. -/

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

theorem Disc.return_map (a : Disc α r h) (hs : 0 < s) (lt : s < r)
    (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ q in atTop, Safe h r s (rightAngle α q) ∧
      ∃ g, Linearizing (perturb h r s (rightAngle α q)) (rot (rightAngle α q)) g ∧
        AnalyticOnNhd ℂ g (ball 0 t) ∧ MapsTo g (ball 0 t) (ball 0 1) := by
  obtain ⟨B,hB,v⟩ := a.nearby hs lt
  obtain ⟨C,hC,u⟩ := uniform ht ht'
  obtain ⟨d,w⟩ := right_sequence a.irrational (mul_pos hC hB)
  filter_upwards [d.eventually v,w,eventually_gt_atTop 0] with q vq wq hq
  obtain ⟨m,p,hp,j⟩ := vq
  refine ⟨m,u _ _ _ p (mul_pos hB (sub_pos.mpr (right_bound α hq).1)) (rot_norm _) hp
    (a.fixed _ _) (a.multiplier hs lt m) j ?_⟩
  intro i hi
  rw [← mul_assoc]
  exact wq.2 i hi

end Stability
end
end ANNS.ChapterIII.Dynamics
