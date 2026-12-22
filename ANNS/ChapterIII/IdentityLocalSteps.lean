module

public import ANNS.ChapterIII.IdentityResolution

/-! # ANNS III.2.71–72. Extending a desingularization given just near the singular locus -/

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
open Reduction Cartier Cartier.Pullback
variable {n : ℕ} {U : Opens R.space}

theorem compact_preimage_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hs : W ⊆ range i.val.base) (hc : IsCompact W) :
    IsCompact (i.val.base ⁻¹' W) := by
  apply (embedding i).toIsEmbedding.isCompact_iff.mpr
  rwa [image_preimage_eq_of_subset hs]

theorem compact_singular (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hs : singular R ⊆ range i.val.base) (hc : IsCompact (singular R)) :
    IsCompact (singular T) := by
  rw [← SingularLocus.preimage_open i]
  exact compact_preimage_open i hs hc

theorem singular_smooth_off (R : LocRingSpC) : SmoothOff R (singular R) :=
  fun _ hx => Classical.byContradiction hx

theorem extend_singular_steps (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R)
    (hs : singular R ⊆ range i.val.base)
    (a : Steps ρ (singular T) n) (k : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R),
      Steps π (singular R) n ∧ IsComplexManifold G ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Nonempty (Square i ρ π) := by
  have hw := (theorem_2_52 h).2.1
  have hd := dense_outside h hr
  have ho := singular_smooth_off R
  obtain ⟨G,π,g,⟨D⟩⟩ := extend_steps a i h hr hw hd hs ho
    (SingularLocus.preimage_open i).ge
  have m := g.over hw hd
  exact ⟨G,π,g,D.manifold m hs ho k,m,iso_regular m,⟨D⟩⟩

theorem finite_from_local_tower (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R)
    (hs : singular R ⊆ range i.val.base) (hc : IsCompact (singular R))
    (t : Tower ρ (singular T)) (k : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (n : ℕ), Steps π (singular R) n ∧
      IsComplexManifold G ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Nonempty (Square i ρ π) := by
  obtain ⟨n,s⟩ := t.compact (compact_singular i hs hc)
  obtain ⟨G,π,g⟩ := extend_singular_steps i h hr hs s k
  exact ⟨G,π,n,g⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
