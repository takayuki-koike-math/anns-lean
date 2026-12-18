module

public import ANNS.ChapterIII.Hypersurfaces
public import ANNS.ChapterIII.MixedBranches

/-! # ANNS III.2.51. Codimension one without being a hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Codimension

open Dimension
open scoped ENat

open Mixed

theorem plane_axis_value (p : M.base) {m : ℕ} (h : localDim M.object p = m) :
    atPoint Mixed.ambient.object (plane ∪ axis) p.val = 3 - m :=
  atPoint_eq (smooth (Mixed.ambient.pure_iff.mpr (Atlas.plain_pure 3) p.val))
    ((ambient_dim (plane ∪ axis) p).symm.trans h)

theorem plane_value (p : M.base) (hp : p.val ∈ plane) :
    atPoint Mixed.ambient.object (plane ∪ axis) p.val = 1 :=
  plane_axis_value p (m := 2) (by simpa using plane_dim p hp)

theorem axis_value (p : M.base) (hp : p.val ∉ plane) :
    atPoint Mixed.ambient.object (plane ∪ axis) p.val = 2 :=
  plane_axis_value p (m := 1) (by simpa using axis_dim p hp)

theorem mixed_codim : codim Mixed.ambient.object (plane ∪ axis) = 1 := by
  refine le_antisymm ?_ (le_global fun x hx ↦ ?_)
  · have h := global_le (R := Mixed.ambient.object) (A := plane ∪ axis)
      (x := vertex.val) (Or.inl rfl)
    rwa [plane_value vertex rfl,Nat.cast_one] at h
  let p : M.base := ⟨x,support.ge hx⟩
  change 1 ≤ (atPoint Mixed.ambient.object (plane ∪ axis) p.val : ℕ∞)
  by_cases h : p.val ∈ plane
  · rw [plane_value p h,Nat.cast_one]
  rw [axis_value p h]
  norm_num

theorem mixed_not_hypersurface : ¬ Hypersurface Mixed.ambient.object (plane ∪ axis) := by
  intro h
  have e := h.2.2 (onLine 1).val (support.le (onLine 1).property)
  have e' := plane_axis_value (onLine 1) (m := 1) (by simpa using line_dim one_ne_zero)
  omega

end Codimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
