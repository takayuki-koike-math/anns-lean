module

public import ANNS.ChapterIII.TowerComponentCriterion
public import ANNS.ChapterIII.IrreducibleComponents

/-! # ANNS III.2.72. Connected components of analytic sets and singular loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Neighbourhoods
open AnalyticGeometry.Codimension Dimension

open Components

/-- A union of connected components of a closed analytic subset is closed
in the ambient complex space, even for an infinite union. -/
theorem closed_component_union {A B : Set R.space} (h : IsComplexSpace R)
    (ha : AnalyticSubset R A) (sub : B ⊆ A)
    (sat : ∀ x ∈ B, connectedComponentIn A x ⊆ B) : IsClosed B := by
  let T := (vanishing R A).object
  let f : T.space → R.space := (vanishing R A).inclusionMap.val.base
  have hf : Topology.IsClosedEmbedding f := (vanishing R A).inclusion_closed
  have ran : range f = A := (vanishing R A).inclusion_range.trans (support_vanishing ha)
  have ht : IsComplexSpace T := (canonical h ha).2.1
  let I := {i : pieces T // f '' family T i ⊆ B}
  have eq : B = f '' (⋃ i : I, family T i.val) := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨p,rfl⟩ := ran.ge (sub hx)
      have mem : p ∈ ⋃ i, family T i := by rw [family_cover ht]; exact mem_univ _
      obtain ⟨i,hi⟩ := mem_iUnion.mp mem
      have conn : _root_.IsPreconnected (family T i) :=
        (piece_properties ht i).2.1.isPreconnected.closure
      have bound : f '' family T i ⊆ A := (image_subset_range _ _).trans ran.le
      have ss := (conn.image f hf.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem f hi) bound
      exact ⟨p,mem_iUnion.mpr ⟨⟨i,ss.trans (sat _ hx)⟩,hi⟩,rfl⟩
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact i.property (mem_image_of_mem f hi)
  rw [eq]
  apply hf.isClosedMap
  have lf : LocallyFinite (fun i : I => family T i.val) :=
    (family_finite ht).comp_injective (g := fun i : I => i.val) Subtype.val_injective
  exact lf.isClosed_iUnion fun i => (family_properties ht i.val).1

theorem closed_except_component {A : Set R.space} (h : IsComplexSpace R)
    (ha : AnalyticSubset R A) (x : R.space) :
    IsClosed (A \ connectedComponentIn A x) := by
  apply closed_component_union h ha sdiff_subset
  intro y hy z hz
  refine ⟨connectedComponentIn_subset _ _ hz,fun hzx => hy.2 ?_⟩
  rw [connectedComponentIn_eq hzx,← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hy.1

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
