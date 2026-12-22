module

public import ANNS.ChapterIII.LocalBlowLower

/-! # ANNS III.2.71–72. Using only the local dimension bound at the good singular points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1190000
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

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension Dimension
open scoped ENat
attribute [local instance] Piece.immersion Piece.fin

theorem NCOff.of_dimension (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, x ∉ W → LocalPresentation R x)
    (d : ∀ x ∈ singular R, x ∉ W → localDim R x ≤ n) : NCOff R W n := by
  intro x hx v
  have p := g x hx v
  have b := d x hx v
  rw [← cast_ambient h x] at b
  have t : ambient R x ≤ n := by exact_mod_cast b
  refine ⟨p,?_⟩
  obtain ⟨a,⟨y,rfl⟩⟩ := piece_of_presentation h hr p
  have l : ambient a.obj y ≤ n := by
    rwa [ambient,Dimension.open_eq] at t
  rw [count_open a.enter h a.space]
  exact (count_dimension a.good y).trans (Nat.succ_le_succ l)

theorem crossings_dimension (h : IsComplexSpace R) (hr : Reduced R)
    (w : AnalyticSubset R W) (c : W ⊆ singular R)
    (k : ∀ x ∈ W, IsCompact (connectedComponentIn W x))
    (g : ∀ x ∈ singular R, x ∉ W → LocalPresentation R x)
    (d : ∀ x ∈ singular R, x ∉ W → localDim R x ≤ n) :
    ResolvedIn R (singular R) n :=
  (NCOff.of_dimension h hr g d).compact_components h hr w c k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
