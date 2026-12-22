module

public import ANNS.ChapterIII.ResolutionPrefixFinite

/-! # ANNS III.2.71–72. Desingularization by locally finite towers versus finite steps near a point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
open OpenRestriction.Levels Separated
variable {φ : T ⟶ R} {ψ : S ⟶ T}

variable {x : R.space} {snc : Prop}

theorem tower_iff_point (h : IsComplexSpace R) :
    TowerNear R x snc ↔ NearPoint (singularIdeal R) x snc False := by
  refine ⟨fun a => a.to_point h,?_⟩
  rintro ⟨L,b,hb,hx,n,S,σ,s,k,d,_⟩
  rw [singular_ideal_pull,singular_support (space_out b h)] at s d
  obtain ⟨t,_⟩ := of_steps s
  exact ⟨L,b,hb,hx,S,σ,k,⟨t⟩,d⟩

theorem tower_iff_finite (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite) :
    (∃ (T : LocRingSpC) (φ : T ⟶ R) (t : Tower φ (singular R)),
      Stationary t ∧ IsComplexManifold T ∧
        (snc → Simple T (φ.val.base ⁻¹' singular R))) ↔
      ∀ y ∈ singular R, TowerNear R y snc := by
  constructor
  · rintro ⟨T,φ,t,_,k,d⟩ y _
    exact ⟨R,𝟙 R,iso_open (Iso.refl R),⟨y,rfl⟩,T,φ,k,⟨t⟩,d⟩
  intro f
  obtain ⟨T,φ,_,k,s,_,_,d⟩ := singular_from_towers h hr hf f
  obtain ⟨t,ht⟩ := of_steps s
  exact ⟨T,φ,t,ht,k,d⟩

theorem finite_tower_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite) (f : ∀ y ∈ singular R, TowerNear R y True) :
    ∃ (T : LocRingSpC) (φ : T ⟶ R), IsComplexManifold T ∧ Over φ (singular R) ∧
      IsoOver φ (smoothOpen R) ∧ Simple T (φ.val.base ⁻¹' singular R) ∧
      ∃ t : Tower φ (singular R), Stationary t ∧ ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {n : ℕ | ¬ IsoOver (t.edge n) (preOpen (t.initial n) U)}.Finite := by
  obtain ⟨T,φ,_,k,s,a,b,d⟩ := germ_2_72 h hr hf f
  obtain ⟨t,ht⟩ := of_steps s
  exact ⟨T,φ,k,a,b,d,t,ht,fun _ hu => t.locally_finite hu⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix
