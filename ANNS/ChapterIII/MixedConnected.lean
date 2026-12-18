module

public import ANNS.ChapterIII.MixedFrames

/-! # ANNS III.2.41. Connectedness of the reduced union and the dimensions away from its vertex -/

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

namespace Dimension

open Branches
open scoped ENat

namespace Mixed

open Atlas

abbrev M := ambient.vanishing (plane ∪ axis)

theorem analytic : AnalyticSubset ambient.object (plane ∪ axis) :=
  analytic_union ((atlas_iff ambient).mpr plane_smooth.analytic)
    ((atlas_iff ambient).mpr axis_smooth.analytic)

theorem modelSpace : IsComplexSpace M.object ∧ Reduced M.object := by
  have h := Reduction.canonical (example_2_31_i ambient.manifold) analytic
  rw [atlas_vanishing] at h
  exact ⟨h.2.1,h.2.2.1⟩

theorem support : M.support = plane ∪ axis :=
  vanishing_support ((atlas_iff ambient).mp analytic)

theorem connected : ConnectedSpace M.object.space := by
  have h : Convex ℝ plane := by
    intro x hx y hy a b _ _ _
    change (a • x + b • y) 2 = 0
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,show x 2 = 0 from hx,show y 2 = 0 from hy,
      smul_zero,smul_zero,add_zero]
  have k : Convex ℝ axis := by
    intro x hx y hy a b _ _ _
    change (a • x + b • y) 0 = 0 ∧ (a • x + b • y) 1 = 0
    simp only [Pi.add_apply,Pi.smul_apply,hx.1,hx.2,hy.1,hy.2,smul_zero,add_zero,and_self]
  change ConnectedSpace M.support
  rw [support,← isConnected_iff_connectedSpace]
  change IsConnected (plane ∪ axis)
  exact ⟨⟨(0 : H 3),Or.inl rfl⟩,IsPreconnected.union (0 : H 3) (s := plane) (t := axis)
    rfl ⟨rfl,rfl⟩ h.isPreconnected k.isPreconnected⟩

theorem pure_closed {S : Set (H 3)} (h : IsSubmanifold ambient S)
    (a : ∀ p : S, Slice.Frame ambient p n m) :
    PureDim (ambient.vanishing S).object n := by
  let e := h.closedIso
  intro p
  let q : S := e.inv.val.base p
  have d : h.atlas.dim q = n := (h.dimension_eq (a q) (a q).here).1
  have g : ModeledAt h.atlas.object q n := d ▸ h.atlas.modeledAt q
  exact g.ofIsoAt e (congrArg (fun f : (ambient.vanishing S).object ⟶ (ambient.vanishing S).object ↦
    f.val.base p) e.inv_hom_id)

def offAxis : Opens (H 3) := ⟨axisᶜ,axis_smooth.closed.isOpen_compl⟩
def offPlane : Opens (H 3) := ⟨planeᶜ,plane_smooth.closed.isOpen_compl⟩

theorem at_plane (p : M.base) (hp : p.val ∉ axis) : ModeledAt M.object p 2 := by
  refine LocalComparison.modeled M _ offAxis ?_ (pure_closed plane_smooth planeFrame) p hp
  intro q hq
  rw [M,← atlas_vanishing,← atlas_vanishing]
  apply vanishing_congr
  filter_upwards [offAxis.isOpen.mem_nhds hq] with y hy
  exact or_iff_left hy

theorem at_axis (p : M.base) (hp : p.val ∉ plane) : ModeledAt M.object p 1 := by
  refine LocalComparison.modeled M _ offPlane ?_ (pure_closed axis_smooth axisFrame) p hp
  intro q hq
  rw [M,← atlas_vanishing,← atlas_vanishing]
  apply vanishing_congr
  filter_upwards [offPlane.isOpen.mem_nhds hq] with y hy
  exact or_iff_right hy

end Mixed

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
