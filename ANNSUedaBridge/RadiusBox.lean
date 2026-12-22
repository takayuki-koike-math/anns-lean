module

public import ANNSUedaBridge.RadiusGraph

/-! # ANNS III.3.11. A compact product containing all linearizers of the prescribed radius. -/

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


def box (r : ℝ) := Set.pi (univ : Set ℕ) (fun j => closedBall (0:ℂ) (2 / r^j))

theorem box_compact (r : ℝ) : IsCompact (box r) :=
  isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem mem_box (hr : 0 < r) : b ∈ box r ↔ ∀ j, ‖b j‖ * r^j ≤ 2 := by
  simp only [box,Set.mem_pi,mem_univ,forall_const,mem_closedBall_zero_iff,
    le_div_iff₀ (pow_pos hr _)]

theorem Disc.coeff (a : Disc α r h) (v : HasFPowerSeriesAt h p 0) (j : ℕ) :
    ‖p.coeff j‖ * r^j ≤ 2 := by
  have t : Continuous (fun s : ℝ => ‖p.coeff j‖ * s^j) := by fun_prop
  apply le_of_tendsto (t.continuousWithinAt (x:=r) (s:=Iio r)).tendsto
  filter_upwards [Ioo_mem_nhdsLT a.pos] with s hs
  have m : closedBall (0:ℂ) s ⊆ ball 0 r := closedBall_subset_ball hs.2
  exact coeff_bound v (fun _ hz => a.hol _ (m hz)) hs.1
    (fun _ hz => a.bound (m (sphere_subset_closedBall hz))) _ rfl

theorem box_radius (hr : 0 < r) (w : b ∈ box r) :
    ENNReal.ofReal r ≤ (expansion b).radius := by
  rw [ENNReal.ofReal]
  apply (expansion b).le_radius_of_bound 2
  intro j
  rw [expansion,FormalMultilinearSeries.ofScalars_norm,Real.coe_toNNReal _ hr.le]
  exact (mem_box hr).mp w j

end Stability
end
end ANNS.ChapterIII.Dynamics
