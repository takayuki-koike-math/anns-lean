module

public import ANNS.ChapterIII.MarkedPrincipalizationInput

/-! # ANNS III.2.71–72. Finishing the compact singular-locus case by principalizing the extended ideal. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along Reduction
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

/-- Finish the compact singular-locus case starting from any finite
smoothing over the singular locus, with no assumption on its exceptional set. -/
theorem refine_singular (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) (g : IsComplexManifold T)
    (s : Steps π (singular R) n) :
    ∃ (S : LocRingSpC) (ψ : S ⟶ T),
      LogResolution (extendIdeal π (singularIdeal R)) ψ ∧
      LogResolution (singularIdeal R) (ψ ≫ π) := by
  have a := s.over (theorem_2_52 h).2.1 (dense_outside h hr)
  rw [← singular_support h] at hc s a
  exact PrincipalizationInput.refine_compact principalization_input s a g (singular_coherent h) hc

theorem resolve_singular_near (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (hc : IsCompact (singular R)) (k : IsComplexManifold S)
    (s : Steps ρ (singular T) n) :
    ∃ (G : LocRingSpC) (φ : G ⟶ R), LogResolution (singularIdeal R) φ := by
  obtain ⟨G,η,a,b,_⟩ := extend_singular_steps i h hr hs s k
  obtain ⟨L,ψ,_,r⟩ := refine_singular h hr hc b a
  exact ⟨L,_,r⟩

theorem resolve_singular_iff (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) :
    (∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π) ↔
      ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧
        Steps π (singular R) n := by
  constructor
  · rintro ⟨T,π,a⟩
    obtain ⟨n,g,s,_⟩ := IdentityGluing.compact_conclusion h a
    exact ⟨T,π,n,g,s⟩
  rintro ⟨T,π,n,g,s⟩
  obtain ⟨S,ψ,_,a⟩ := refine_singular h hr hc g s
  exact ⟨S,_,a⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
