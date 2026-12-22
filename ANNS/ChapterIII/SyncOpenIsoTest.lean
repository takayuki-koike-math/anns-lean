module

public import ANNS.ChapterIII.SyncGlobalChanges

/-! # ANNS III.2.71–72. Recognizing isomorphisms by local sections of a modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}

theorem identity_restriction (h : IsoOver π U) :
    Nonempty (Square (inclusion R U) (𝟙 _) π) := by
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image (inclusion R U) π
  have b : IsIso q := (square_iso_iff d (OpenLift.incl_range _ _)).mpr h
  exact move_domain d (asIso q) (w := 𝟙 _) (Category.comp_id q).symm

theorem section_square (a : Over π Z) [LocallyRingedSpace.IsOpenImmersion i.val]
    {v : G ⟶ T} (l : v ≫ π = i) : Nonempty (Square i (𝟙 G) π) := by
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image i π
  obtain ⟨f,hf⟩ := d.factor v (by rw [l])
  have := OpenLift.mono i
  have e : f ≫ q = 𝟙 G := by
    apply (cancel_mono i).mp
    rw [Category.assoc,← d.comm,← Category.assoc,hf,l,Category.id_comp]
  have w := OpenRestriction.modification d a
  have g : q ≫ f = 𝟙 J :=
    unique_over w w.source w.sourceReduced w.dense
      (by rw [Category.assoc,e,Category.comp_id]) (Category.id_comp _)
  exact move_domain d ⟨q,f,g,e⟩ (w := 𝟙 G) (Category.comp_id q).symm

theorem iso_from_sections (a : Over π Z)
    (s : ∀ x ∈ U, ∃ (V : Opens R.space) (_ : x ∈ V)
      (v : R.restrict V ⟶ T), v ≫ π = inclusion R V) :
    IsoOver π U := by
  let i := inclusion R U
  have b := space_out i a.target
  have d := a.downstairs.preimage (embedding i).isOpenMap
  have r := ReducedFunctions.reduced_open i a.targetReduced
  suffices ∃! v, v ≫ π = i by
    obtain ⟨v,hv,_⟩ := this
    obtain ⟨D⟩ := section_square a hv
    exact (square_iso_iff D (OpenLift.incl_range _ _)).mp (by infer_instance)
  apply lift_local (i := i) a b r d
  intro x
  obtain ⟨V,hx,v,hv⟩ := s (i.val.base x) x.property
  let j := inclusion _ (preOpen i V)
  have m : range (j ≫ i).val.base ⊆ range (inclusion R V).val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨y,rfl⟩
    exact y.property
  refine ⟨_,j,OpenLift.factor _ _ m ≫ v,inferInstance,⟨⟨x,hx⟩,rfl⟩,?_⟩
  rw [Category.assoc,hv,OpenLift.factor_comp]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
