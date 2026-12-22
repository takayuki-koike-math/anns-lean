module

public import ANNS.ChapterIII.PairComplexDescent
public import ANNS.ChapterIII.EmptyModification

/-! # ANNS III.2.71–72. An injective morphism locally given by open immersions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open

theorem embedding (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    Topology.IsOpenEmbedding i.val.base :=
  PresheafedSpace.IsOpenImmersion.base_open (f := i.val.toHom)

theorem open_stalk (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (x : T.space) :
    IsIso (i.val.stalkMap x) := inferInstanceAs (IsIso (i.val.toHom.stalkMap x))

theorem open_near (i : T ⟶ R) (p : R ⟶ S) [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion (i ≫ p).val] (x : T.space) :
    Filter.map p.val.base (𝓝 (i.val.base x)) = 𝓝 (p.val.base (i.val.base x)) ∧
      IsIso (p.val.stalkMap (i.val.base x)) := by
  constructor
  · rw [← (embedding i).map_nhds_eq,Filter.map_map]
    exact (embedding (i ≫ p)).map_nhds_eq x
  · have h := open_stalk (i ≫ p) x
    rw [comp_stalk] at h
    have hi := open_stalk i x
    exact IsIso.of_isIso_comp_right _ (i.val.stalkMap x)

theorem immersion_of_local (p : R ⟶ S) (hinj : Function.Injective p.val.base)
    (h : ∀ x : R.space, ∃ (T : LocRingSpC) (i : T ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧
        LocallyRingedSpace.IsOpenImmersion (i ≫ p).val) :
    LocallyRingedSpace.IsOpenImmersion p.val := by
  have h' (x : R.space) :
      Filter.map p.val.base (𝓝 x) = 𝓝 (p.val.base x) ∧ IsIso (p.val.stalkMap x) := by
    obtain ⟨T,i,hi,⟨y,rfl⟩,hu⟩ := h x
    exact open_near i p y
  have : ∀ x, IsIso (p.val.stalkMap x) := fun x => (h' x).2
  exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso p.val
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap p.val.base.hom.continuous hinj
      (IsOpenMap.of_nhds_le fun x => (h' x).1.ge))

theorem map_comp (i : T ⟶ R) (p : R ⟶ S) {f : T ⟶ S} (h : i ≫ p = f) (x : T.space) :
    p.val.base (i.val.base x) = f.val.base x :=
  congrArg (fun k : T ⟶ S => k.val.base x) h

theorem cover_immersion (i : T ⟶ R) (j : L ⟶ R) (p : R ⟶ S)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    [LocallyRingedSpace.IsOpenImmersion (i ≫ p).val]
    [LocallyRingedSpace.IsOpenImmersion (j ≫ p).val]
    (h : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range j.val.base)
    (hinj : Function.Injective p.val.base) :
    LocallyRingedSpace.IsOpenImmersion p.val := by
  apply immersion_of_local p hinj
  intro x
  rcases h x with hx | hx
  · exact ⟨T,i,inferInstance,hx,inferInstance⟩
  · exact ⟨L,j,inferInstance,hx,inferInstance⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
