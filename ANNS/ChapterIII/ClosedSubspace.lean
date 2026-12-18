module

public import ANNS.ChapterIII.ClosedObject

/-! # ANNS III.2.28. Formula (156) and its structure maps, without assuming radicality -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

/-- The support is computed with the module cokernel, the ring quotient by sheafification.
The same construction applies to any ideal in a complex locally ringed space. -/
theorem formula_156 :
    J.support = {p | Nontrivial (fiber (cokernel J.sub.ι) p)} ∧
    Nonempty ((TopCat.Sheaf.pullback CommRingCat J.j).obj J.quotient ≅ J.object.space.sheaf) ∧
    Nonempty (J.quotient ≅ (TopCat.Sheaf.pushforward CommRingCat J.j).obj J.object.space.sheaf) ∧
    (∀ U : Opens R.space,
      Nonempty (J.quotientPresheaf.obj (op U) ≃+* (Sections R.space U ⧸ J.onOpen U))) ∧
    RingQuotient.HasLocalLifts J.inclusionMap.val.c ∧
    (∀ p : J.base, Nonempty (J.Q p ≃+* J.object.space.presheaf.stalk p) ∧
      Nonempty (J.object.space.residueField p ≃+* ℂ)) :=
  ⟨J.support_eq,⟨J.restrictionIso⟩,⟨J.quotientIso⟩,fun U ↦ ⟨J.quotient_sections U⟩,
    J.local_lifts,fun p ↦ ⟨⟨J.stalkQuotient p⟩,⟨J.residueField p⟩⟩⟩

theorem inclusion_closed : Topology.IsClosedEmbedding J.inclusionMap.val.base :=
  J.closed.isClosedEmbedding_subtypeVal

theorem inclusion_range : Set.range J.inclusionMap.val.base = J.support :=
  Set.ext fun p ↦ ⟨by rintro ⟨q,rfl⟩; exact q.property,fun h ↦ ⟨⟨p,h⟩,rfl⟩⟩

/-- Every defining ideal in III.2.28 has coherent generators locally. -/
theorem definition_2_28 {X : Type} [TopologicalSpace X] (A : Atlas X)
    (K : DefiningIdeal A.object) (h : K.IsCoherent) :
    A.AnalyticSubset K.support ∧ Topology.IsClosedEmbedding K.inclusionMap.val.base ∧
    Set.range K.inclusionMap.val.base = K.support ∧
    (∀ p : X, ∃ (U : Opens X), p ∈ U ∧ ∃ (r : ℕ) (s : Fin r → Sec K.asModule U),
      Spans K.asModule s ∧ ∀ y : U, y.val ∈ K.support ↔ ∀ i, (s i).val.val y = 0) ∧
    (∀ p : K.base, Function.Surjective (K.germRestrict p) ∧
      RingHom.ker (K.germRestrict p) = K.atPoint p.val) := by
  refine ⟨analytic_support A K h.1,K.inclusion_closed,K.inclusion_range,?_,
    fun p ↦ ⟨K.germRestrict_surjective p,K.germRestrict_ker p⟩⟩
  intro p
  obtain ⟨U,hp,r,s,hs⟩ := h.1 p
  refine ⟨U,hp,r,s,hs,fun y ↦ (K.support_eqns s hs y).trans ?_⟩
  exact forall_congr' fun i ↦ iff_of_eq (congrArg (· = 0) (Atlas.value (A := A) (s i).val y))

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
