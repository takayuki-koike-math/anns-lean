module

public import ANNS.ChapterIII.ResolvePullback

/-! # ANNS III.2.72. The compact singular-locus form of III.2.72 derived from the two explicitly named inputs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open Reduction

abbrev singularIdeal (R : LocRingSpC) := vanishing R (singular R)

theorem singular_support (h : IsComplexSpace R) : (singularIdeal R).support = singular R :=
  support_vanishing (theorem_2_52 h).2.1

theorem singular_coherent (h : IsComplexSpace R) : (singularIdeal R).IsCoherent :=
  theorem_2_163 h (theorem_2_52 h).2.1

theorem resolve_singular (d : DesingularizationInput) (p : PrincipalizationWithGluing)
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π := by
  obtain ⟨T,ρ,m,g,a,s⟩ := finite_desingularization d h hr hc
  rw [← singular_support h] at hc a s
  obtain ⟨S,ψ,_,b⟩ := refine_compact p s a g (singular_coherent h) hc
  exact ⟨S,_,b⟩

theorem remark_2_72_compact (d : DesingularizationInput) (p : PrincipalizationWithGluing)
    (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧ Steps π (singular R) n ∧
      Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Crossings.Simple T (π.val.base ⁻¹' singular R) := by
  obtain ⟨T,π,b⟩ := resolve_singular d p h hr hc
  obtain ⟨n,hn⟩ := b.steps
  have hs := b.principal.normal
  have he := b.proper
  rw [singular_support h] at hn he hs
  exact ⟨T,π,n,b.smooth,hn,he,iso_regular he,hs⟩

theorem compact_space (d : DesingularizationInput) (p : PrincipalizationInput)
    (h : IsComplexSpace R) (hr : Reduced R) [CompactSpace R.space] :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π := by
  have hc := (singular_closed R).isCompact
  obtain ⟨T,ρ,m,g,a,s⟩ := finite_desingularization d h hr hc
  have : CompactSpace T.space := ⟨a.proper.isCompact_preimage
    (show IsCompact (univ : Set R.space) from isCompact_univ)⟩
  rw [← singular_support h] at hc a s
  obtain ⟨hj,hn,_⟩ := conditions_after a g (singular_coherent h) hc
  obtain ⟨S,ψ,b⟩ := compact_resolution p g hj hn
  exact ⟨S,_,resolve_through s a b⟩

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
