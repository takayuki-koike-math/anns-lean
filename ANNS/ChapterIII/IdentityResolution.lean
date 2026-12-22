module

public import ANNS.ChapterIII.IdentityPrincipalization
public import ANNS.ChapterIII.CompactSingularLocus

/-! # ANNS III.2.71–72. The compact singular locus case with the original local input -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open IdentityGluing Cartier Cartier.Pullback
variable {U V : Opens R.space} {I : DefiningIdeal R}

open Reduction

theorem PrincipalizationInput.refine_compact (p : PrincipalizationInput)
    {φ : T ⟶ R} {m : ℕ} (s : Steps φ I.support m) (a : Over φ I.support)
    (g : IsComplexManifold T) (hi : I.IsCoherent) (hc : IsCompact I.support) :
    ∃ (S : LocRingSpC) (ψ : S ⟶ T), LogResolution (extendIdeal φ I) ψ ∧
      LogResolution I (ψ ≫ φ) :=
  Resolution.refine_compact p.withGluing s a g hi hc

theorem PrincipalizationInput.resolve_singular (p : PrincipalizationInput)
    (d : DesingularizationInput) (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π :=
  Resolution.resolve_singular d p.withGluing h hr hc

/-- The two existence inputs can be evaluated on the particular data needed:
a desingularization tower over R, followed by a local principalization near the
inverse image of the singular locus. -/
theorem resolve_singular_from_local (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) {ρ : T ⟶ R}
    (k : IsComplexManifold T) (t : Tower ρ (singular R))
    {U : Opens T.space} (hu : ρ.val.base ⁻¹' singular R ⊆ (U : Set T.space))
    (b : LocalConstruction (extendIdeal ρ (singularIdeal R)) U) :
    ∃ (S : LocRingSpC) (ψ : S ⟶ T),
      LogResolution (extendIdeal ρ (singularIdeal R)) ψ ∧
      LogResolution (singularIdeal R) (ψ ≫ ρ) := by
  obtain ⟨n,st⟩ := t.compact hc
  have a := st.over (theorem_2_52 h).2.1 (dense_outside h hr)
  rw [← singular_support h] at hc st a hu
  obtain ⟨hi,hn,_⟩ := conditions_after a k (singular_coherent h) hc
  have hs : (extendIdeal ρ (singularIdeal R)).support ⊆ U := by
    rw [extend_support]
    exact hu
  have u := b.enlarge (V := ⊤) k (analytic_support _ hi.1) (hn.dense k hi.1) hs le_top
  obtain ⟨S,ψ,c⟩ := (u.resolve k hi hn).global k hi hn rfl
  exact ⟨S,ψ,c,resolve_through st a c⟩

theorem PrincipalizationInput.remark_2_72_compact (p : PrincipalizationInput)
    (d : DesingularizationInput) (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧ Steps π (singular R) n ∧
      Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Crossings.Simple T (π.val.base ⁻¹' singular R) :=
  Resolution.remark_2_72_compact d p.withGluing h hr hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
