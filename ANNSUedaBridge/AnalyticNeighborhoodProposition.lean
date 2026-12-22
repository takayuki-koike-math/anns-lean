module

public import ANNSUedaBridge.AnalyticNeighborhoodCriterion
public import Mathlib.CategoryTheory.Skeletal

/-! # ANNS IV.1.7, 9–11. Analytic neighborhood spaces and model independence of the center -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

/-- Definition IV.1.9. Isomorphism classes of analytic neighborhood models. -/
abbrev AnalyticNeighborhoodSpace := Skeleton ANM

namespace ANM

variable {A B : ANM}

/-- The analytic neighborhood space of a model. -/
abbrev space (A : ANM) : AnalyticNeighborhoodSpace := toSkeleton A

theorem space_eq_iff : A.space = B.space ↔ Nonempty (A ≅ B) :=
  toSkeleton_eq_toSkeleton_iff

theorem space_eq_iff_biholomorphic :
    A.space = B.space ↔ ∃ (U : Opens A.X.space) (V : Opens B.X.space),
      A.support ⊆ U ∧ B.support ⊆ V ∧
      ∃ e : A.X.restrict U ≅ B.X.restrict V, Matches A B e :=
  space_eq_iff.trans iso_iff

/-- Proposition IV.1.10. A specified isomorphism gives a specified
isomorphism of the centers. -/
def centerIso (e : A ≅ B) : A.center ≅ B.center := centerFunctor.mapIso e

theorem centerIso_hom (e : A ≅ B) : (centerIso e).hom = centerMap e.hom := rfl

theorem proposition_1_10 (h : A.space = B.space) : Nonempty (A.center ≅ B.center) :=
  ⟨centerIso (Skeleton.isoOfEq h)⟩

end ANM

namespace AnalyticNeighborhoodSpace

/-- A choice of representative. -/
def model (X : AnalyticNeighborhoodSpace) : ANM := (fromSkeleton ANM).obj X

theorem model_space (X : AnalyticNeighborhoodSpace) : X.model.space = X :=
  toSkeleton_fromSkeleton_obj X

/-- Definition IV.1.11. The isomorphism class of the reduced center. -/
def center (X : AnalyticNeighborhoodSpace) : Skeleton LocRingSpC :=
  ANM.centerFunctor.mapSkeleton.obj X

theorem center_space (A : ANM) : A.space.center = toSkeleton A.center :=
  ANM.centerFunctor.mapSkeleton_obj_toSkeleton A

theorem center_eq {A : ANM} {X : AnalyticNeighborhoodSpace} (h : A.space = X) :
    X.center = toSkeleton A.center := h ▸ center_space A

theorem unique_center (X : AnalyticNeighborhoodSpace) :
    ∃! Z : Skeleton LocRingSpC, ∀ A : ANM, A.space = X → Z = toSkeleton A.center := by
  refine ⟨X.center, fun _ h => center_eq h, ?_⟩
  intro Y h
  exact (h _ X.model_space).trans (center_eq X.model_space).symm

end AnalyticNeighborhoodSpace
end
end ANNS.ChapterIV