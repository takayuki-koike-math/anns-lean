module

public import ANNS.ChapterI.CWRealize

/-! # Global homeomorphism from the simplicial CW structure
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.SimplicialStars.Cells.Structure

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
variable (T : Structure X)

theorem realize_restrict (i : Index X) : Continuous ((disk i).domRestrict T.realize) := by
  have he : (disk i).domRestrict T.realize =
      fun x ↦ (⟨(T.chart i x).val,T.nodes i,⟨i,rfl⟩,(T.chart i x).property⟩ :
          realization T.complex) := by
    funext x
    exact Subtype.ext (T.on_disk x.val i x.property)
  rw [he]
  exact (continuous_subtypeVal.comp (T.chart i).continuous).subtype_mk _

variable [T2Space X]

theorem continuous_realize : Continuous T.realize := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  let V (i : Index X) := Subtype.val '' (((disk i).domRestrict T.realize) ⁻¹' s)
  have he : T.realize ⁻¹' s = ⋃ i, V i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := exists_disk x
      exact mem_iUnion.mpr ⟨i,⟨x,hi⟩,hx,rfl⟩
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  have hl : LocallyFinite V := (disk_finite T).subset fun i _ ⟨x,_,e⟩ ↦ e ▸ x.property
  exact hl.isClosed_iUnion (fun i ↦ (show IsClosed (disk i) from isClosed_closedCell).isClosedMap_subtypeVal
    _ (hs.preimage (T.realize_restrict i)))

theorem closed_realize : IsClosedMap T.realize := by
  intro s hs
  let V (i : Index X) := T.realize '' (disk i ∩ s)
  have he : T.realize '' s = ⋃ i, V i := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := exists_disk x
      exact mem_iUnion.mpr ⟨i,x,⟨hi,hx⟩,rfl⟩
    · intro h
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp h
      exact ⟨x,hx.2,rfl⟩
  rw [he]
  have hl : LocallyFinite V := T.piece_finite.subset fun i ↦ by
    rw [← T.realize_image]
    exact image_mono inter_subset_left
  exact hl.isClosed_iUnion fun i ↦
    (((show IsCompact (disk i) from isCompact_closedCell).inter_right hs).image
      T.continuous_realize).isClosed

/-- Gluing the finite-simplex charts gives the actual global homeomorphism. -/
def homeomorph : X ≃ₜ realization T.complex :=
  (Equiv.ofBijective T.realize T.realize_bijective).toHomeomorphOfContinuousClosed
    T.continuous_realize T.closed_realize

def triangulation : Triangulation X (Nodes X) :=
  ⟨T.complex,T.homeomorph,T.finite_closedFaceIn⟩

include T in
theorem triangulable : Triangulable X := ⟨Nodes X,⟨T.triangulation⟩⟩

end ANNS.SimplicialStars.Cells.Structure
