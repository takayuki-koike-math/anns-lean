module

public import ANNS.ChapterIII.PerezContactNest

/-! # ANNS III.3.24. Transporting (248) throughout an annulus. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

open Collar

variable {η g : Circle ≃ₜ Circle} {p : PreservesUnitOrientation η} {u : Circle}

/-- Every point in the open annulus lies on one of the invariant curves. -/
theorem conjugacy (a : RealAnalytic η p) (v : Univalent η H)
    (b : Extends g G) (eq : ∀ z : Circle, g (η z) = η (u*z)) :
    ∀ᶠ z in outside, G (H z) = H ((u:ℂ)*z) := by
  apply radial
  filter_upwards [curves_of_extensions a b v u eq] with s hs
  intro z
  have hz := hs.2 z
  rw [curve,curve,Circle.coe_mul,mul_left_comm (s:ℂ) (u:ℂ)] at hz
  exact hz

theorem transport (ex : Exterior K h) (k : SiegelCompactum f K) (o : IsOpen U)
    (i : K ⊆ U) (j : U ⊆ f.source) (a : RealAnalytic η p) (v : Univalent η H)
    (b : Extends g G) (eq : ∀ z : Circle, g (η z) = η (u*z)) (l : 1 < r)
    (represent : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) :
    ∀ᶠ z in outside, 1 < ‖H z‖ ∧ h (H z) ∈ U ∧
      f (h (H z)) = h (H ((u:ℂ)*z)) := by
  obtain ⟨s,hs,t⟩ := ex.outer_collar o i
  filter_upwards [maps_ring a v.toExtends (lt_min l hs),conjugacy a v b eq] with z hz he
  obtain ⟨zr,zs⟩ := lt_min_iff.mp hz.2
  have hu := t (H z) hz.1 zs
  have ht : f (h (H z)) ∈ h.target := by
    rw [ex.target,mem_compl_iff,k.mem_image_iff (j hu)]
    exact ex.avoids hz.1
  refine ⟨hz.1,hu,?_⟩
  rw [← he,represent _ hz.1 zr,h.right_inv ht]

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
