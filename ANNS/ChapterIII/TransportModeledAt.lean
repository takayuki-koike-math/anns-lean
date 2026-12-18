module

public import ANNS.ChapterIII.CompareIdeals

/-! # ANNS III.2.31. Transporting a dimension-specific coordinate patch across an isomorphism -/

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

theorem ModeledAt.ofIsoAt (h : ModeledAt R x n) (e : R ≅ T) {y : T.space}
    (he : e.hom.val.base x = y) : ModeledAt T y n := by
  obtain ⟨a,rfl⟩ := h.patch
  let b : Patch T y :=
    { dim := a.dim
      V := a.V
      i := a.i ≫ e.hom
      immersion := by
        change LocallyRingedSpace.IsOpenImmersion (a.i.val ≫ (LocRingSpC.forget.mapIso e).hom)
        infer_instance
      center := a.center
      atCenter := (congrArg e.hom.val.base a.atCenter).trans he }
  exact b.modeledAt b.center_mem

theorem ModeledAt.open_image (h : ModeledAt R x n) (u : R ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion u.val] :
    ModeledAt T (u.val.base x) n := by
  obtain ⟨a,rfl⟩ := h.patch
  let b : Patch T (u.val.base x) :=
    { dim := a.dim
      V := a.V
      i := a.i ≫ u
      immersion := by
        change LocallyRingedSpace.IsOpenImmersion (a.i.val ≫ u.val)
        infer_instance
      center := a.center
      atCenter := congrArg u.val.base a.atCenter }
  exact b.modeledAt b.center_mem

end ANNS.ChapterIII.ComplexGeometry
