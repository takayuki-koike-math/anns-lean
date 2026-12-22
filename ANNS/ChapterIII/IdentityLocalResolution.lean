module

public import ANNS.ChapterIII.IdentityLocalSteps

/-! # ANNS III.2.71–72. Extending a log resolution of the singular ideal -/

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

theorem singular_ideal_pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    extendIdeal i (singularIdeal R) = singularIdeal T := by
  rw [singularIdeal,vanishing_pull,SingularLocus.preimage_open]

theorem extend_singular_principalization (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (a : Steps ρ (singular T) n) (k : IsComplexManifold S)
    (d : Principalized (singularIdeal T) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Steps π (singular R) n ∧
      LogResolution (singularIdeal R) π ∧ Nonempty (Square i ρ π) := by
  obtain ⟨G,π,g,hg,m,_,⟨D⟩⟩ := extend_singular_steps i h hr hs a k
  have hw : AnalyticSubset R (singularIdeal R).support := by
    rw [singular_support h]
    exact m.analytic
  have hd : Dense (singularIdeal R).supportᶜ := by
    rw [singular_support h]
    exact m.downstairs
  exact ⟨G,π,g,resolve_of_steps (n := n) hw hd hg (by rwa [singular_support h])
    (D.principalized hg hw (by rwa [singular_support h]) (by rwa [singular_ideal_pull])),⟨D⟩⟩

theorem extend_singular_resolution (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hs : singular R ⊆ range i.val.base)
    (a : LogResolution (singularIdeal T) ρ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R),
      LogResolution (singularIdeal R) π ∧ Nonempty (Square i ρ π) := by
  obtain ⟨n,t⟩ := a.steps
  rw [singular_support (space_out i h)] at t
  obtain ⟨G,π,_,g,D⟩ := extend_singular_principalization i h hr hs t a.smooth a.principal
  exact ⟨G,π,g,D⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
