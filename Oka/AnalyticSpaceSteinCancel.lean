module

public import Oka.AnalyticSpaceSteinCompose

/-! Cancellation of Stein projections and characterization of the two degenerate cases of a Stein factorization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}

theorem SteinProjection.cancel (h : SteinProjection q) (e : SteinProjection (q ≫ k)) :
    SteinProjection k where
  proper := Normalize.proper_right (l := q.base) rfl e.proper h.onto
  structure_iso := by
    apply (Evaluated.iso_iff _).mpr
    intro U
    have a := (h.sections (pre k.base U)).injective
    constructor
    · exact fun s t l => (e.sections U).injective
        (congrArg (pull q.lift.σ (pre k.base U)) l)
    intro t
    obtain ⟨s,p⟩ := (e.sections U).surjective (pull q.lift.σ (pre k.base U) t)
    exact ⟨s,a p⟩

theorem SteinProjection.comp_iff (h : SteinProjection q) :
    SteinProjection (q ≫ k) ↔ SteinProjection k :=
  ⟨h.cancel,h.comp⟩

namespace IsSteinFactorization
variable (e : IsSteinFactorization f q k)
include e

theorem projection_iff : SteinProjection f ↔ IsIso k := by
  rw [← e.factor,e.projection.comp_iff]
  exact ⟨fun h => h.iso_of_finite e.finite.finite,
    fun _ => SteinProjection.of_iso (asIso k)⟩

theorem finite_iff : (∀ y, (Fiber f.base y).Finite) ↔ IsIso q := by
  constructor
  · intro h
    apply e.projection.iso_of_finite
    intro w
    apply (h (k.base w)).subset
    intro x hx
    exact (base_apply e.factor x).symm.trans (congrArg k.base hx)
  intro h y
  have hi : Function.Injective q.base := Function.LeftInverse.injective
    (g := (inv q).base) (base_apply (IsIso.hom_inv_id q))
  apply (Set.Finite.preimage (Set.injOn_of_injective hi) (e.finite.finite y)).subset
  intro x hx
  exact (base_apply e.factor x).trans hx
end IsSteinFactorization
end Oka.Grauert.AnalyticSpace
