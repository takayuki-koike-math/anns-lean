module

public import ANNSUedaBridge.AmbientDiskUnivalent

/-! # ANNS III.3.10. The parameterization is biholomorphic onto its open image. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
def region (h : ℂ → ℂ) (R : ℝ≥0∞) := h '' eball 0 R

def inverse (h : ℂ → ℂ) (R : ℝ≥0∞) := invFunOn h (eball 0 R)

theorem Chart.open_image (w : Chart f μ U h R) (a : Ambient f μ U) :
    IsOpen (region h R) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have u := w.hol _ hz
  have t := isOpen_eball.mem_nhds hz
  rw [← u.hasStrictDerivAt.map_nhds_eq (Welding.univalent_deriv u t (w.inj a))]
  exact image_mem_map t

theorem Chart.left (w : Chart f μ U h R) (a : Ambient f μ U) :
    LeftInvOn (inverse h R) h (eball 0 R) := (w.inj a).leftInvOn_invFunOn

theorem Chart.on_region (w : Chart f μ U h R) (a : Ambient f μ U) (u : x ∈ region h R) :
    AnalyticAt ℂ (inverse h R) x ∧ inverse h R x ∈ eball (0:ℂ) R ∧
      h (inverse h R x) = x := by
  obtain ⟨z,hz,rfl⟩ := u
  rw [w.left a hz]
  have b := w.hol _ hz
  have t := isOpen_eball.mem_nhds hz
  exact ⟨Welding.analytic_inv b (Welding.univalent_deriv b t (w.inj a)) (w.inj a) t,hz,rfl⟩
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
