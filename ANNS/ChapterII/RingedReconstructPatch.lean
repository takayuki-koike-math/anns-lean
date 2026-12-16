module

public import ANNS.ChapterII.RingedReconstruct

/-! # II.3.97. Charts supplied by local isomorphisms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


abbrev euclid (V : Opens E) := (Functions.smooth 𝓘(ℝ,E) (TopCat.of V)).object

structure Patch (X : LocRingSpC) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : X.space) where
  V : Opens E
  i : euclid V ⟶ X
  immersion : LocallyRingedSpace.IsOpenImmersion i.val
  center : V
  atCenter : i.val.base center = p

attribute [instance] Patch.immersion

def LocallyEuclidean (X : LocRingSpC) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ p : X.space, ∃ (U : Opens X.space) (V : Opens E), p ∈ U ∧ Nonempty (X.restrict U ≅ euclid V)

namespace Patch
variable {p q : X.space} (a : Patch X E p) (b : Patch X E q)

def ofIso {U : Opens X.space} (hp : p ∈ U) {V : Opens E} (e : X.restrict U ≅ euclid V) :
    Patch X E p where
  V := V
  i := e.inv ≫ inclusion X U
  immersion := by
    change LocallyRingedSpace.IsOpenImmersion
      ((forget.mapIso e).inv ≫ X.space.ofRestrict U.isOpenEmbedding)
    infer_instance
  center := e.hom.val.base ⟨p,hp⟩
  atCenter := congrArg (fun f : X.restrict U ⟶ X.restrict U ↦
    (f.val.base ⟨p,hp⟩ : U).val) e.hom_inv_id

def chart : OpenPartialHomeomorph X.space E :=
  have : Nonempty a.V := ⟨a.center⟩
  have : Nonempty (euclid a.V).space.toPresheafedSpace := ⟨a.center⟩
  (a.immersion.base_open.toOpenPartialHomeomorph a.i.val.base).symm.trans
    (a.V.openPartialHomeomorphSubtypeCoe this)

theorem source : a.chart.source = Set.range a.i.val.base := by
  unfold chart
  rw [OpenPartialHomeomorph.trans_source,Opens.openPartialHomeomorphSubtypeCoe_source,
    Set.preimage_univ,Set.inter_univ,OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem target : a.chart.target = a.V := by
  unfold chart
  rw [OpenPartialHomeomorph.trans_target,Opens.openPartialHomeomorphSubtypeCoe_target,
    OpenPartialHomeomorph.symm_target,Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
    Set.preimage_univ,Set.inter_univ]

theorem chart_i (x : a.V) : a.chart (a.i.val.base x) = x.val :=
  have : Nonempty (euclid a.V).space.toPresheafedSpace := ⟨x⟩
  congrArg Subtype.val (a.immersion.base_open.toOpenPartialHomeomorph_left_inv _ (x := x))

theorem symm_chart (x : a.V) : a.chart.symm x.val = a.i.val.base x :=
  (congrArg a.chart.symm (a.chart_i x)).symm.trans
    (a.chart.left_inv (a.source.symm ▸ (show a.i.val.base x ∈ Set.range a.i.val.base from ⟨x,rfl⟩)))

theorem center_mem : p ∈ a.chart.source := by
  rw [a.source]
  exact ⟨a.center,a.atCenter⟩

end Patch

end LocRingSpC
end ANNS.ChapterII.Ringed
