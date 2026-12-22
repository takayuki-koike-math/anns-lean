module

public import ANNS.ChapterIII.IdentityLocalResolution

/-! # ANNS III.2.71–72. Two local inputs for a compact singular locus -/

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

/-- Both the desingularization and the subsequent principalization can be given
only on neighborhoods. The square compares the answer with the chosen refinement. -/
theorem from_two_neighborhoods (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (hc : IsCompact (singular R)) (t : Tower ρ (singular T)) (k : IsComplexManifold S)
    {V : Opens S.space} (hv : ρ.val.base ⁻¹' singular T ⊆ (V : Set S.space))
    (b : LocalConstruction (extendIdeal ρ (singularIdeal T)) V) :
    ∃ (L : LocRingSpC) (ψ : L ⟶ S) (G : LocRingSpC) (π : G ⟶ R),
      LogResolution (extendIdeal ρ (singularIdeal T)) ψ ∧
      LogResolution (singularIdeal T) (ψ ≫ ρ) ∧ LogResolution (singularIdeal R) π ∧
      Nonempty (Square i (ψ ≫ ρ) π) := by
  obtain ⟨L,ψ,dp,a⟩ := resolve_singular_from_local (space_out i h)
    (ReducedFunctions.reduced_open i hr) (compact_singular i hs hc) k t hv b
  obtain ⟨G,π,g,D⟩ := extend_singular_resolution i h hr hs a
  exact ⟨L,ψ,G,π,dp,a,g,D⟩

theorem from_local_tower (p : PrincipalizationInput)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (hc : IsCompact (singular R)) (t : Tower ρ (singular T)) (k : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogResolution (singularIdeal R) π := by
  obtain ⟨G,π,n,s,g,m,_,_⟩ := finite_from_local_tower i h hr hs hc t k
  rw [← singular_support h] at hc s m
  obtain ⟨L,ψ,_,b⟩ := p.refine_compact s m g (singular_coherent h) hc
  exact ⟨L,ψ ≫ π,b⟩

theorem compact_conclusion (h : IsComplexSpace R) (a : LogResolution (singularIdeal R) π) :
    ∃ n : ℕ, IsComplexManifold G ∧ Steps π (singular R) n ∧
      Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Crossings.Simple G (π.val.base ⁻¹' singular R) := by
  obtain ⟨n,g⟩ := a.steps
  have m := a.proper
  have e := a.principal.normal
  rw [singular_support h] at g m e
  exact ⟨n,a.smooth,g,m,iso_regular m,e⟩

theorem remark_2_72_neighborhood (p : PrincipalizationInput)
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R))
    (hu : singular R ⊆ U) {f : S ⟶ R.restrict U}
    (t : Tower f (singular (R.restrict U))) (k : IsComplexManifold S) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (n : ℕ),
      IsComplexManifold G ∧ Steps π (singular R) n ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Crossings.Simple G (π.val.base ⁻¹' singular R) := by
  have hs : singular R ⊆ range (inclusion R U).val.base := by
    rwa [OpenLift.incl_range]
  obtain ⟨G,π,a⟩ := from_local_tower p (inclusion R U) h hr hs hc t k
  exact ⟨G,π,compact_conclusion h a⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
