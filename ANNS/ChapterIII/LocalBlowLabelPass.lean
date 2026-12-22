module

public import ANNS.ChapterIII.LocalBlowLabelResolve

/-! # ANNS III.2.71–72. Preservation of other selected parts even when they meet over the exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
open Monomial Monomial.LocalCrossing
open Depth
variable {C : Set R.space} {x : R.space} {y : T.space}

open Branches IdentityGluing.Neighbourhoods
variable {Y H : Set R.space}

/-- Inverse image of another selected part disjoint from the support
away from W. No disjointness is needed along W. -/
theorem Label.pull (v : Label R W Y n) (p : Over π Z)
    (d : ∀ x ∈ Y, x ∉ W → x ∉ Z) :
    Label G (π.val.base ⁻¹' W) (π.val.base ⁻¹' Y) n := by
  refine ⟨analytic_preimage v.analytic _,v.pull_inside _,?_⟩
  intro y hy e
  obtain ⟨T,i,hi,m,b⟩ := p.away
  obtain ⟨x,rfl⟩ := m.ge (d _ hy e)
  obtain ⟨q,t⟩ := v.good _ hy e
  have g := LocalPresentation.preimage (c := i ≫ π) (y := x) q p.target p.targetReduced
  refine ⟨g.image i,?_⟩
  rw [count_open i p.source (space_out i p.source),
    ← count_open (i ≫ π) p.target (space_out i p.source)]
  exact t

/-- All unselected parts retain their bounds. All modifications, even
those needed for the center, are supported on the original singular
locus intersected with Y. -/
theorem Label.pass (v : Label R W Y n) (h : IsComplexSpace R) (hr : Reduced R)
    (a : CompactAnalyticParts R W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (s : Series π (Y ∩ singular R) n),
      Over π (Y ∩ singular R) ∧
      (∀ x ∈ singular G, π.val.base x ∈ Y → π.val.base x ∈ W) ∧
      (∀ (H : Set R.space) (m : ℕ), Label R W H m →
        (∀ x ∈ H, x ∉ W → x ∉ Y) →
        Label G (π.val.base ⁻¹' W) (π.val.base ⁻¹' H) m) ∧
      ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
        (s.activeStages U).Finite := by
  obtain ⟨G,π,⟨s⟩,u⟩ := v.resolve h hr a (SingularLocus.analytic h)
    (dense_outside h hr) Subset.rfl
  have z := v.support h (SingularLocus.analytic h)
  have d : Dense (Y ∩ singular R)ᶜ :=
    (dense_outside h hr).mono (compl_subset_compl.mpr inter_subset_right)
  have p := (s.modification z d).modification
  exact ⟨G,π,s,p,u,fun _ _ l t => l.pull p (fun x hx e c => t x hx e c.1),
    fun _ => s.finite z d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
