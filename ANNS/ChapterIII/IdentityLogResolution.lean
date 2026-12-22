module

public import ANNS.ChapterIII.IdentityCrossings
public import ANNS.ChapterIII.PrincipalizationInput

/-! # ANNS III.2.71–72. Gluing a principalization to the identity with the same number of steps -/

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
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable {I : DefiningIdeal R}

namespace Square

include I in
theorem principalized (D : Square i ρ π)
    (k : IsComplexManifold G) (hw : AnalyticSubset R I.support)
    (hs : I.support ⊆ range i.val.base)
    (a : Principalized (extendIdeal i I) ρ) : Principalized I π := by
  refine ⟨D.invertible hw hs a.invertible,D.simple k hw hs ?_⟩
  have h := a.normal
  rwa [extend_support] at h

end Square

theorem extend_principalization (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hw : AnalyticSubset R I.support) (hd : Dense I.supportᶜ)
    (hs : I.support ⊆ range i.val.base) {n : ℕ}
    (a : Steps ρ (extendIdeal i I).support n) (k : IsComplexManifold S)
    (d : Principalized (extendIdeal i I) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R),
      Steps π I.support n ∧ LogResolution I π ∧ Nonempty (Square i ρ π) := by
  rw [extend_support] at a
  obtain ⟨G,π,g,kg,⟨D⟩⟩ := extend_smooth_steps i h hw hd hs a k
  exact ⟨G,π,g,resolve_of_steps hw hd kg g (D.principalized kg hw hs d),⟨D⟩⟩

theorem extend_resolution (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (hw : AnalyticSubset R I.support) (hd : Dense I.supportᶜ)
    (hs : I.support ⊆ range i.val.base) (a : LogResolution (extendIdeal i I) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogResolution I π ∧ Nonempty (Square i ρ π) := by
  obtain ⟨n,t⟩ := a.steps
  obtain ⟨G,π,_,g,D⟩ := extend_principalization i h hw hd hs t a.smooth a.principal
  exact ⟨G,π,g,D⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
