module

public import ANNS.ChapterII.FaceNeighborhoodSubcomplex
public import ANNS.ChapterII.FlatExtensionRetract

/-! # ANNS II.3.117. Restriction equivalence and unique flat extension on each chosen neighborhood. -/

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

def restrictEquiv (G : Type) [CommGroup G] [TopologicalSpace G] :
    Group₁ (TopCat.of N) G ≃ Group₁ (TopCat.of Z) G where
  toFun := action (X := TopCat.of N) (Y := TopCat.of Z) G (along r.subset)
  invFun := action (X := TopCat.of Z) (Y := TopCat.of N) G r.retract
  left_inv x := by
    rw [action_comp]
    exact (action_homotopic (X := TopCat.of N) (Y := TopCat.of N)
      r.equiv.right_inv x).trans (action_id x)
  right_inv x := by
    rw [action_comp]
    exact (action_homotopic (X := TopCat.of Z) (Y := TopCat.of Z)
      r.equiv.left_inv x).trans (action_id x)

omit [ContinuousSMul G F] in
theorem restrictEquiv_apply (P : Presented (TopCat.of N) G F) :
    restrictEquiv r G (classOfBundle P) = classOfBundle (restrict P r.subset) :=
  (restriction_action r.subset P).symm

omit [ContinuousSMul G F] in
theorem restrict_class_iff (P Q : Presented (TopCat.of N) G F) :
    classOfBundle (restrict P r.subset) = classOfBundle (restrict Q r.subset) ↔
      classOfBundle P = classOfBundle Q := by
  rw [← restrictEquiv_apply,← restrictEquiv_apply,(restrictEquiv r G).injective.eq_iff]

variable [IsTopologicalGroup G]

theorem extends_on (L : Presented (TopCat.of Z) G F) :
    (restrict (byRetraction r.retract L) r.subset).Isomorphic L :=
  retract_exists _ r.retract r.equiv.left_inv L

theorem unique_on (v : F) (hv : Function.Injective (fun g : G ↦ g • v))
    (L : Presented (TopCat.of Z) G F) (P : Presented (TopCat.of N) G F)
    (e : (restrict P r.subset).Isomorphic L) :
    P.Isomorphic (byRetraction r.retract L) :=
  retract_unique r.subset r.retract r.equiv.right_inv v hv _ _ L e (extends_on r L)

end ANNS.ChapterII.Transition.FlatClass.Extension
