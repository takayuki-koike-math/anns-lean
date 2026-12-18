module

public import ANNS.ChapterII.FaceNeighborhoodCells

/-! # ANNS III.2.55. The realization of an induced triangulation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Filter Topology
namespace ANNS.ChapterIII.Triangulations

open SimplicialStars SimplicialStars.Cells Topology.RelCWComplex
open scoped Classical

variable {X : Type} [TopologicalSpace X]

variable {ι : Type} {K L : PreAbstractSimplicialComplex ι} {A : Set X}

theorem realize_mono (h : L.faces ⊆ K.faces) : realization L ⊆ realization K := by
  rintro x ⟨s,hs,hx⟩
  exact ⟨s,h hs,hx⟩

theorem restricted_finite (h : L.faces ⊆ K.faces) (ht : LocallyFinite (closedFaceIn K)) :
    LocallyFinite (closedFaceIn L) := by
  have e : Function.Injective (Set.inclusion h) := Set.inclusion_injective h
  have hc : Continuous (Set.inclusion (realize_mono h)) :=
    continuous_subtypeVal.subtype_mk _
  exact (ht.comp_injective e).preimage_continuous hc

def restricted (T : Triangulation X ι) (h : L.faces ⊆ T.complex.faces)
    (he : ∀ x, x ∈ A ↔ (T.homeomorph x).val ∈ realization L) :
    Triangulation A ι where
  complex := L
  locallyFinite := restricted_finite h T.locallyFinite
  homeomorph :=
    { toFun := fun x ↦ ⟨(T.homeomorph x.val).val,(he x.val).mp x.property⟩
      invFun := fun y ↦ ⟨T.homeomorph.symm (Set.inclusion (realize_mono h) y),
        (he _).mpr (by rw [T.homeomorph.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (T.homeomorph.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext
        (congrArg (fun z : realization T.complex ↦ z.val) (T.homeomorph.apply_symm_apply (Set.inclusion (realize_mono h) y)))
      continuous_toFun :=
        (continuous_subtypeVal.comp (T.homeomorph.continuous.comp continuous_subtypeVal)).subtype_mk _
      continuous_invFun :=
        (T.homeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _ }

end ANNS.ChapterIII.Triangulations
