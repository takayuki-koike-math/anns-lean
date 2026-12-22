module

public import ANNS.ChapterIII.MarkedPrincipalizationCompact
public import ANNS.ChapterIII.SeparationResolution

/-! # ANNS III.2.71–72. A compact singular locus requires only smoothing on a neighbourhood. -/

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

open Reduction

open Monomial.Separation

theorem finite_of_log (h : IsComplexSpace R) (hr : Reduced R)
    (a : LogResolution (singularIdeal R) π) : FiniteResolution R := by
  obtain ⟨n,g,s,_,_,e⟩ := IdentityGluing.compact_conclusion h a
  exact (Monomial.Separation.of_steps h hr g s le_rfl e).finite

theorem finite_of_local_steps (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (hc : IsCompact (singular R)) (k : IsComplexManifold S)
    (s : Steps ρ (singular T) n) : FiniteResolution R := by
  obtain ⟨G,φ,p⟩ := resolve_singular_near i h hr hs hc k s
  exact finite_of_log h hr p

theorem finite_iff_tower (h : IsComplexSpace R) (hr : Reduced R) (hc : IsCompact (singular R)) :
    FiniteResolution R ↔ ∃ (T : LocRingSpC) (π : T ⟶ R),
      IsComplexManifold T ∧ Nonempty (Tower π (singular R)) := by
  constructor
  · rintro ⟨T,π,g,_,_,_,_,t,_⟩
    exact ⟨T,π,g,⟨t⟩⟩
  rintro ⟨T,π,g,⟨t⟩⟩
  obtain ⟨n,s⟩ := t.compact hc
  obtain ⟨S,ψ,_,a⟩ := refine_singular h hr hc g s
  exact finite_of_log h hr a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
