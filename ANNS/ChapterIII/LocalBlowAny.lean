module

public import ANNS.ChapterIII.LocalBlowAcross

/-! # ANNS III.2.71–72. Checking local finite factorization near the exceptional locus only -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 772000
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

theorem near_any (a : Over π W)
    (b : ∀ K : Set R.space, IsCompact K → FiniteNear π W K) : Factored π W := by
  intro K k
  obtain ⟨T,i,S,ρ,n,hi,u,⟨D⟩,s⟩ := b (K ∩ W) (k.inter_right (analytic_closed a.analytic))
  have m := modification D a
  exact ⟨n,Bound.extend D a u fun E _ => steps_on_square E m s⟩

/-- No smoothness at any point of the base is necessary for this equivalence. -/
theorem factored_any_iff (a : Over π W) :
    Factored π W ↔ OnOpens π W :=
  ⟨Factored.on_opens,fun b => near_any a fun _ => b.near a.target⟩

theorem across_iff [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (a : Over π W) (w : W ⊆ range i.val.base) :
    Factored π W ↔ Factored ρ (i.val.base ⁻¹' W) :=
  ⟨fun t => t.pull D,Factored.extend D a w⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
