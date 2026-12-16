module

public import ANNS.ChapterII.FlatExtensionFunctor

/-! # II.3.117. On any specified deformation-retract neighborhood use the retraction itself -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical
open Topology Filter unitInterval


variable {G F : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [ContinuousSMul G F]
    {Z : Set X} {N : Opens X} (h : Z ⊆ N) (r : C(↥N,↥Z))

/-- The extension built by gluing the pullback transition functions along r. -/
def byRetraction (L : Presented (TopCat.of Z) G F) : Presented (TopCat.of N) G F :=
  ⟨(Datum.mk L.space.Index (L.space.atlas.cocycle.pullback r)).bundle F,
    L.space.atlas.cocycle.pullback_isFlat r L.flat⟩

omit [IsTopologicalGroup G] in
theorem byRetraction_transition (L : Presented (TopCat.of Z) G F)
    (i j : L.space.Index) (x : N) :
    (byRetraction r L).space.atlas.transition i j x =
      L.space.atlas.transition i j (r x) := rfl

omit [IsTopologicalGroup G] in
theorem byRetraction_class (L : Presented (TopCat.of Z) G F) :
    classOfBundle (byRetraction r L) =
      action (X := TopCat.of Z) (Y := TopCat.of N) G r (classOfBundle L) := by
  unfold classOfBundle
  rw [action_cech]
  rfl

omit [IsTopologicalGroup G] [ContinuousSMul G F] in
theorem restriction_action (P : Presented (TopCat.of N) G F) :
    classOfBundle (restrict P h) =
      action (X := TopCat.of N) (Y := TopCat.of Z) G (along h) (classOfBundle P) := by
  unfold classOfBundle
  rw [action_cech]
  rfl

theorem retract_exists (hr : ContinuousMap.Homotopic (r.comp (along h)) (ContinuousMap.id _))
    (L : Presented (TopCat.of Z) G F) :
    (restrict (byRetraction r L) h).Isomorphic L := by
  apply iso_of_class_eq
  rw [restriction_action,byRetraction_class,action_comp,
    action_homotopic hr,action_id]

omit [IsTopologicalGroup G] [ContinuousSMul G F] in
theorem retract_injective
    (hr : ContinuousMap.Homotopic ((along h).comp r) (ContinuousMap.id _))
    (P Q : Presented (TopCat.of N) G F)
    (e : classOfBundle (restrict P h) = classOfBundle (restrict Q h)) :
    classOfBundle P = classOfBundle Q := by
  rw [restriction_action,restriction_action] at e
  have k := congrArg (action (X := TopCat.of Z) (Y := TopCat.of N) G r) e
  rw [action_comp,action_comp] at k
  have t (a : Group₁ (TopCat.of N) G) :
      action (X := TopCat.of N) (Y := TopCat.of N) G ((along h).comp r) a = a :=
    (action_homotopic hr a).trans (action_id a)
  rwa [t,t] at k

/-- Here both extensions are already defined on the same neighborhood, and the
homotopy into it yields uniqueness there without another shrinking. -/
theorem retract_unique
    (hr : ContinuousMap.Homotopic ((along h).comp r) (ContinuousMap.id _))
    (v : F) (hv : Function.Injective (fun g : G ↦ g • v))
    (P Q : Presented (TopCat.of N) G F) (L : Presented (TopCat.of Z) G F)
    (p : (restrict P h).Isomorphic L) (q : (restrict Q h).Isomorphic L) : P.Isomorphic Q :=
  iso_of_class_eq P Q (retract_injective h r hr P Q
    ((class_eq_of_orbit _ _ v hv p).trans (class_eq_of_orbit _ _ v hv q).symm))

end Extension
end FlatClass
end ANNS.ChapterII.Transition
