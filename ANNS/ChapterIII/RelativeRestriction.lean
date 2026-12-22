module

public import ANNS.ChapterIII.RelativeTower

/-! # ANNS III.2.71–72. Restriction of the entire tower and of all its arrows -/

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
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {M N : LocRingSpC} {φ : L ⟶ T} {ψ : C ⟶ T}

/-- An identification on the given open, including the maps between successive
levels and from the final space. -/
structure TowerSquare (i : T ⟶ R) {A : Set T.space}
    (t : Tower ρ A) (g : Tower π W) where
  total : Square i ρ π
  level : ∀ n, Square i (t.initial n) (g.initial n)
  edge : ∀ n, (level (n+1)).lift ≫ g.edge n = t.edge n ≫ (level n).lift
  tail : ∀ n, total.lift ≫ g.tail n = t.tail n ≫ (level n).lift

theorem extend_tower (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (H : Ambient i W) {A : Set T.space} (he : i.val.base ⁻¹' W = A) (t : Tower ρ A) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (g : Tower π W),
      Over π W ∧ Nonempty (TowerSquare i t g) := by
  subst A
  exact ⟨_,_,H.tower t,(H.limitSpace t).modification,
    ⟨⟨H.final_square t,H.initial_square t,H.edge_patch t,H.tail_patch t⟩⟩⟩

open Reduction

theorem extend_singular_tower (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (k : IsComplexManifold S) (t : Tower ρ (singular T)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (g : Tower π (singular R)),
      IsComplexManifold G ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
        Nonempty (TowerSquare i t g) := by
  have H : Ambient i (singular R) :=
    ⟨h,hr,(theorem_2_52 h).2.1,dense_outside h hr,hs,singular_smooth_off R⟩
  obtain ⟨G,π,g,m,⟨D⟩⟩ := extend_tower i H (SingularLocus.preimage_open i) t
  exact ⟨G,π,g,D.total.manifold m hs H.regular k,m,iso_regular m,⟨D⟩⟩

theorem extend_snc_tower (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (k : IsComplexManifold S) (t : Tower ρ (singular T))
    (a : Crossings.Simple S (ρ.val.base ⁻¹' singular T)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (g : Tower π (singular R)),
      IsComplexManifold G ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Crossings.Simple G (π.val.base ⁻¹' singular R) ∧ Nonempty (TowerSquare i t g) := by
  obtain ⟨G,π,g,hg,m,b,⟨D⟩⟩ := extend_singular_tower i h hr hs k t
  exact ⟨G,π,g,hg,m,b,D.total.simple hg m.analytic hs
    (by rwa [SingularLocus.preimage_open]),⟨D⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
