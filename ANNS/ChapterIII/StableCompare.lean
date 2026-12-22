module

public import ANNS.ChapterIII.StableCenters

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Stages

variable {b : Stages R W} {n m : ℕ} {B : Set (b.level n).space}

/-- An open subset of a later stage has the lifting property as soon as
it maps into the stationary open of an earlier stage. -/
theorem Settled.admits_at (a : b.Settled n B) (d : n ≤ m)
    {j : T ⟶ b.level m} [LocallyRingedSpace.IsOpenImmersion j.val]
    (h : ∀ x, (j ≫ b.between n m d).val.base x ∉ B) :
    b.Admits (j ≫ b.initial m) := by
  have r := b.initial_over m
  refine ⟨ReducedFunctions.reduced_open j r.sourceReduced,
    r.dense.preimage (embedding j).isOpenMap,?_⟩
  let i := inclusion (b.level n) (outside a.choose.analytic)
  have hs : range (j ≫ b.between n m d).val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact range_subset_iff.mpr h
  let u := OpenLift.factor i (j ≫ b.between n m d) hs
  have e : u ≫ i = j ≫ b.between n m d := OpenLift.factor_comp _ _ _
  intro k
  obtain ⟨v,hv⟩ := a.choose_spec k
  change v ≫ b.initial k = i ≫ b.initial n at hv
  exact ⟨u ≫ v,by rw [Category.assoc,hv,← Category.assoc,e,Category.assoc,b.between_initial d]⟩

/-- Restricting any finite transition over the complement of B is
an open immersion. The left inverse from stationarity is also a right
inverse by reducedness and the dense regular complement. -/
theorem Settled.away (a : b.Settled n B) (d : n ≤ m) :
    Away (b.between n m d) B := by
  let p := b.between n m d
  let i := inclusion (b.level n) (outside a.choose.analytic)
  let j := Modification.incl p a.choose.analytic
  have e : range j.val.base = p.val.base ⁻¹' Bᶜ := OpenLift.incl_range _ _
  refine ⟨_,j,inferInstance,e,?_⟩
  have hi := a.admits i fun x => x.property
  obtain ⟨v,hv⟩ := hi.2.2 m
  have hv' : v ≫ p = i := by
    apply hi.unique (space_out i (b.initial_over n).source) _ rfl
    rw [Category.assoc,b.between_initial d]
    exact hv
  have hs : range v.val.base ⊆ range j.val.base := by
    rw [e]
    rintro _ ⟨x,rfl⟩
    change (v ≫ p).val.base x ∉ B
    rw [hv']
    exact x.property
  have ht : range (j ≫ p).val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨x,rfl⟩
    exact x.property
  let w := OpenLift.factor j v hs
  let u := OpenLift.factor i (j ≫ p) ht
  have hw : w ≫ j = v := OpenLift.factor_comp _ _ _
  have hu : u ≫ i = j ≫ p := OpenLift.factor_comp _ _ _
  have h₁ : w ≫ u = 𝟙 _ := by
    let := OpenLift.mono i
    apply (cancel_mono i).mp
    rw [Category.assoc,hu,← Category.assoc,hw,hv',Category.id_comp]
  have h₂ : u ≫ w = 𝟙 _ := by
    let := OpenLift.mono j
    apply (cancel_mono j).mp
    rw [Category.assoc,hw,Category.id_comp]
    have hj := a.admits_at d (j := j) fun x => x.property
    apply hj.unique (space_out j (b.initial_over m).source) _ rfl
    rw [Category.assoc,hv,← Category.assoc,hu,Category.assoc,b.between_initial d]
  let E : _ ≅ _ := ⟨u,w,h₂,h₁⟩
  change LocallyRingedSpace.IsOpenImmersion (j ≫ p).val
  rw [← hu]
  have := iso_open E
  exact comp_open E.hom i

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
