module

public import ANNS.ChapterIII.LocalBlowPartResolution

/-! # ANNS III.2.71–72. One good point on each noncompact connected analytic subset suffices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1030000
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

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension Dimension
open scoped ENat

/-- It suffices to find one good point in each noncompact connected
closed analytic subset of the singular set. No analyticity assumption
on the complement of the good points occurs in this criterion. -/
theorem noncompact_test (h : IsComplexSpace R) (hr : Reduced R)
    (u : ∀ C ⊆ singular R, AnalyticSubset R C → IsConnected C → ¬ IsCompact C →
      ∃ x ∈ C, LocalPresentation R x ∧ Depth.count R x ≤ n+1) :
    ResolvedIn R (singular R) n := by
  let W := {x ∈ singular R | ¬ (LocalPresentation R x ∧ Depth.count R x ≤ n+1)}
  have a : NCOff R W n := fun _ b v => Classical.byContradiction fun e => v ⟨b,e⟩
  apply a.parts h hr
  intro C c t k
  by_contra e
  obtain ⟨x,hx,g⟩ := u C (fun _ p => (c p).1) t k e
  exact (c hx).2 g

theorem noncompact_dimension_test (h : IsComplexSpace R) (hr : Reduced R)
    (u : ∀ C ⊆ singular R, AnalyticSubset R C → IsConnected C → ¬ IsCompact C →
      ∃ x ∈ C, LocalPresentation R x ∧ localDim R x ≤ n) :
    ResolvedIn R (singular R) n := by
  let W := {x ∈ singular R | ¬ (LocalPresentation R x ∧ localDim R x ≤ n)}
  have a (x) (b : x ∈ singular R) (v : x ∉ W) : LocalPresentation R x ∧ localDim R x ≤ n :=
    Classical.byContradiction fun e => v ⟨b,e⟩
  have t := NCOff.of_dimension (W := W) h hr
    (fun x b v => (a x b v).1) (fun x b v => (a x b v).2)
  apply t.parts h hr
  intro C c k g
  by_contra e
  obtain ⟨x,hx,l⟩ := u C (fun _ p => (c p).1) k g e
  exact (c hx).2 l

theorem compact_complement (h : IsComplexSpace R) (hr : Reduced R)
    (c : IsCompact K) (g : ∀ x ∈ singular R, x ∉ K → LocalPresentation R x)
    (d : ∀ x ∈ singular R, x ∉ K → localDim R x ≤ n) :
    ResolvedIn R (singular R) n :=
  (NCOff.of_dimension h hr g d).parts h hr
    fun _ l v _ => c.of_isClosed_subset (analytic_closed v) l

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
