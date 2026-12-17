module

public import ANNS.ChapterIII.ComplexManifold

/-! # ANNS III.2.1. Coordinate charts obtained from (138) -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

namespace Patch

variable (a : Patch R x) (b : Patch R y)

def toChart : Chart R.space :=
  have : Nonempty (model a.V).space.toPresheafedSpace := ⟨a.center⟩
  ⟨a.dim,(a.immersion.base_open.toOpenPartialHomeomorph a.i.val.base).symm.trans
    (a.V.openPartialHomeomorphSubtypeCoe ⟨a.center⟩)⟩

theorem source : a.toChart.e.source = range a.i.val.base := by
  have : Nonempty (model a.V).space.toPresheafedSpace := ⟨a.center⟩
  change ((a.immersion.base_open.toOpenPartialHomeomorph a.i.val.base).symm.trans
    (a.V.openPartialHomeomorphSubtypeCoe ⟨a.center⟩)).source = _
  rw [OpenPartialHomeomorph.trans_source,Opens.openPartialHomeomorphSubtypeCoe_source,
    preimage_univ,inter_univ,OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem target : a.toChart.e.target = (a.V : Set (H a.dim)) := by
  have : Nonempty (model a.V).space.toPresheafedSpace := ⟨a.center⟩
  change ((a.immersion.base_open.toOpenPartialHomeomorph a.i.val.base).symm.trans
    (a.V.openPartialHomeomorphSubtypeCoe ⟨a.center⟩)).target = _
  rw [OpenPartialHomeomorph.trans_target,Opens.openPartialHomeomorphSubtypeCoe_target,
    OpenPartialHomeomorph.symm_target,Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ,inter_univ]

theorem mem (v : a.V) : a.i.val.base v ∈ a.toChart.e.source := by
  rw [a.source]
  exact mem_range_self v

theorem center_mem : x ∈ a.toChart.e.source := by
  rw [a.source]
  exact ⟨a.center,a.atCenter⟩

theorem chart_i (v : a.V) : a.toChart.e (a.i.val.base v) = v.val :=
  have : Nonempty (model a.V).space.toPresheafedSpace := ⟨v⟩
  congrArg Subtype.val (a.immersion.base_open.toOpenPartialHomeomorph_left_inv _ (x := v))

theorem symm_chart (v : a.V) : a.toChart.e.symm v.val = a.i.val.base v :=
  (congrArg a.toChart.e.symm (a.chart_i v)).symm.trans
    (a.toChart.e.left_inv (a.mem v))

theorem all {z : R.space} (h : z ∈ a.toChart.e.source) :
    z ∈ imageOpen a.i ⊤ := by
  rw [a.source] at h
  obtain ⟨v,rfl⟩ := h
  exact ⟨v,trivial,rfl⟩

theorem modeledAt {z : R.space} (hz : z ∈ a.toChart.e.source) : ModeledAt R z a.dim := by
  let W := ChartModel.source a.toChart
  have : LocallyRingedSpace.IsOpenImmersion (inclusion R W).val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _
  refine ⟨W,a.V,hz,⟨sameRange (inclusion R W) a.i ?_⟩⟩
  rw [← a.source]
  ext v
  exact ⟨fun ⟨w,hw⟩ ↦ hw ▸ w.property,fun hv ↦ ⟨⟨v,hv⟩,rfl⟩⟩

end Patch

end ANNS.ChapterIII.ComplexGeometry
