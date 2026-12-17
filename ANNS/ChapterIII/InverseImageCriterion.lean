module

public import ANNS.ChapterII.PullbackStalkCriterion

/-! # ANNS III.2.8(ii). Ringed inverse images detected by the actual stalk morphisms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.PullbackStalk
open TopCat.Presheaf

variable {R T : RingedSpace.{0}} (f : R ⟶ T)

theorem adjoint_stalk (x : R) :
    unitPoint f x ≫ (pointRing x).map (adjointSharp f).hom = f.hom.stalkMap x := by
  have he : (pointRing x).map (adjointSharp f).hom = (baseSharp f).hom.stalkMap x := by
    apply (scalarSource f).stalk_hom_ext
    intro U hu
    exact (stalkFunctor_map_germ U x hu (adjointSharp f).hom).trans
      (PresheafedSpace.stalkMap_germ (baseSharp f).hom U x hu).symm
  rw [he]
  exact CommRingCat.hom_ext (PullbackStalk.factor f x)

theorem inverse_image_criterion :
    IsIso (adjointSharp f) ↔ ∀ x : R, IsIso (f.hom.stalkMap x) := by
  rw [isIso_iff_stalkFunctor_map_iso]
  refine forall_congr' fun x ↦ ?_
  have := unitPoint_iso f x
  rw [← adjoint_stalk f x]
  exact ⟨fun h ↦ by infer_instance,fun h ↦
    IsIso.of_isIso_comp_left (unitPoint f x) ((pointRing x).map (adjointSharp f).hom)⟩

theorem inverse_image_of_inducing (hi : Topology.IsInducing f.hom.base) (hs : IsIso f.hom.c) :
    IsIso (adjointSharp f) := by
  apply (inverse_image_criterion f).mpr
  intro x
  have : IsIso (R.presheaf.stalkPushforward CommRingCat f.hom.base x) :=
    stalkPushforward.stalkPushforward_iso_of_isInducing _ hi R.presheaf x
  rw [PresheafedSpace.Hom.stalkMap]
  infer_instance

end ANNS.ChapterIII.ComplexGeometry
