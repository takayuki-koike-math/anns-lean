module

public import ANNS.ChapterII.FaceNeighborhoodSquare
public import ANNS.ChapterII.FaceNeighborhoodLines
public import ANNS.ChapterII.FlatChernPull

/-! # ANNS II.3.117. The flat extension is exactly inverse restriction in both cohomology theories. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Transition.FlatClass.Extension

open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open FaceNeighborhood Topology
open scoped Classical
variable {X : TopCat.{0}} {ι G F : Type} [CommGroup G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [ContinuousSMul G F]
    {Z : Set X} {N : Opens X} (r : StrongRetraction Z N)
open OrderedCech.TopologicalComparison.SingularEdge
attribute [local instance] OrderedCech.has_ext
variable (T : Triangulation X ι)

omit [ContinuousSMul G F] in
theorem action_eq {Y : TopCat.{0}} (f : Y ⟶ X) (x : Group₁ X G) :
    action G f.hom x = globalPull f (Additive G) 1 x := by
  obtain ⟨κ,c,hc,rfl⟩ := cech_surjective x
  rw [action_cech,ContinuousAtlas.pull_flat]

omit [ContinuousSMul G F] in
theorem restrictEquiv_eq (x : Group₁ (TopCat.of N) G) :
    restrictEquiv r G x = cechRestriction T r (Additive G) 1 x :=
  action_eq r.i x

omit [ContinuousSMul G F] in
theorem restrictEquiv_symm_eq (x : Group₁ (TopCat.of Z) G) :
    (restrictEquiv r G).symm x = (cechRestriction T r (Additive G) 1).symm x :=
  action_eq r.p x

omit [ContinuousSMul G F] in
theorem restrict_derived (P : Presented (TopCat.of N) G F) :
    globalMap _ 1 (classOfBundle (restrict P r.subset)) =
      sheafRestriction T r (Additive G) 1 (globalMap _ 1 (classOfBundle P)) := by
  rw [← restrictEquiv_apply,restrictEquiv_eq r T,restriction_global]

theorem byRetraction_cech (L : Presented (TopCat.of Z) G F) :
    classOfBundle (byRetraction r.retract L) =
      (cechRestriction T r (Additive G) 1).symm (classOfBundle L) :=
  (byRetraction_class r.retract L).trans (action_eq r.p _)

theorem byRetraction_derived (L : Presented (TopCat.of Z) G F) :
    globalMap _ 1 (classOfBundle (byRetraction r.retract L)) =
      (sheafRestriction T r (Additive G) 1).symm (globalMap _ 1 (classOfBundle L)) := by
  apply (sheafRestriction T r (Additive G) 1).injective
  rw [restriction_global,byRetraction_cech r T,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem byRetraction_singular (L : Presented (TopCat.of Z) G F) :
    SingularEdge.comparison (TopCat.of N) (Additive G) 1
        (classOfBundle (byRetraction r.retract L)) =
      (r.singular (Additive G) 1).symm
        (SingularEdge.comparison (TopCat.of Z) (Additive G) 1 (classOfBundle L)) := by
  rw [byRetraction_class]
  exact (congrArg (SingularEdge.comparison (TopCat.of N) (Additive G) 1)
    (action_eq r.p (classOfBundle L))).trans (SingularEdge.natural r.p _)

end ANNS.ChapterII.Transition.FlatClass.Extension
