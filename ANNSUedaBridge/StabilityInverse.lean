module

public import ANNSUedaBridge.StabilityUnivalent

/-! # ANNS III.3.11. Analytic inverse and its image. -/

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

def undo (h : ℂ → ℂ) (r : ℝ) : ℂ → ℂ := invFunOn h (ball 0 r)

theorem Disc.open_image (a : Disc α r h) : IsOpen (h '' ball 0 r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have u := a.hol _ hz
  have t := isOpen_ball.mem_nhds hz
  rw [← u.hasStrictDerivAt.map_nhds_eq (univalent_deriv u t a.inj)]
  exact image_mem_map t

theorem Disc.undo (a : Disc α r h) (hz : z ∈ ball (0:ℂ) r) :
    Stability.undo h r (h z) = z := a.inj.leftInvOn_invFunOn hz

theorem Disc.on_image (a : Disc α r h) {w : ℂ} (hw : w ∈ h '' ball 0 r) :
    AnalyticAt ℂ (Stability.undo h r) w ∧ Stability.undo h r w ∈ ball (0:ℂ) r ∧
      h (Stability.undo h r w) = w := by
  obtain ⟨z,hz,rfl⟩ := hw
  rw [a.undo hz]
  have u := a.hol _ hz
  have t := isOpen_ball.mem_nhds hz
  exact ⟨analytic_inv u (univalent_deriv u t a.inj) a.inj t,hz,rfl⟩

end Stability
end
end ANNS.ChapterIII.Dynamics
