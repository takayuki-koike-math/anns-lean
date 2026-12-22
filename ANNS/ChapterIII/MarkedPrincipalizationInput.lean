module

public import ANNS.ChapterIII.MarkedLogResolution
public import ANNS.ChapterIII.IdentityLocalTower

/-! # ANNS III.2.71–72. Principalization with identity gluing, including compact support on a noncompact base. -/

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
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

/-- Discharge the construction input used in the original statement and in
the extension to a compact nonunit locus. -/
theorem principalization_input : PrincipalizationInput := by
  intro R h I hi hn C hc
  obtain ⟨U,hU,T,π,a,_⟩ := Marked.theorem_2_71 h hi hn hc
  obtain ⟨n,p⟩ := a.steps
  exact ⟨U,hU,T,π,n,a.smooth,p,a.principal.invertible,a.principal.normal⟩

theorem principalization_with_gluing : PrincipalizationWithGluing :=
  PrincipalizationInput.withGluing principalization_input

theorem compact_support (g : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact I.support) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (a : LogResolution I π),
      ∃! E : Cartier.Divisor T,
        (∃ he : Effective E, extendIdeal π I = Twist.ideal he) ∧ HasSNC (toWeil a.smooth E) := by
  obtain ⟨T,π,a⟩ := Resolution.compact_support principalization_with_gluing g hi hn hc
  exact ⟨T,π,a,a.formula_168⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
