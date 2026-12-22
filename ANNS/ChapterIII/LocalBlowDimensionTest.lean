module

public import ANNS.ChapterIII.LocalBlowDimensionNear

/-! # ANNS III.2.71–72. A crossing point on each noncompact connected analytic subset, with no common dimension bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1330000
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
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension Dimension Components
open scoped ENat
attribute [local instance] Piece.immersion Piece.fin

namespace ByDimension
variable (h : IsComplexSpace R) (r : Reduced R)
    (g : ∀ x ∈ singular R, x ∉ W → LocalPresentation R x)

include g in
theorem good (e : x ∉ W) : LocalPresentation R x := by
  by_cases b : x ∈ regular R
  · exact presentation_regular b
  exact g x b e

include h r g in
theorem selected (n : ℕ) : Label R W (part h n) n := by
  refine Label.of_off h r (analytic h n)
    (fun _ hx v => inside h r (good g v) hx) ?_
  refine NCOff.of_dimension h r (fun x _ t => good g (fun b => t (.inl b))) ?_
  intro x _ t
  have a : x ∈ part h n := Classical.byContradiction fun b => t (.inr b)
  exact (part_dim h r (good g fun b => t (.inl b)) a).le

/-- The nth part uses precisely the bound n+1 on the number of
branches, without a bound on dimensions over the whole space. -/
def labels : Labels R W where
  part := part h
  bound := id
  label := selected h r g
  finite := finite h
  apart := fun {_ _} ne _ b v t => ne (unique h r (good g v) b t)
  cover := fun x _ _ => cover h x

include h r g in
theorem resolve (c : CompactAnalyticParts R W) : OrderedResolution R :=
  (labels h r g).resolve h r c

end ByDimension

/-- No common dimension or branch bound, either for the space or for
the points where crossing presentations are found. -/
theorem noncompact_crossing (h : IsComplexSpace R) (r : Reduced R)
    (u : ∀ C ⊆ singular R, AnalyticSubset R C → IsConnected C → ¬ IsCompact C →
      ∃ x ∈ C, LocalPresentation R x) : OrderedResolution R := by
  let W := (goodPart R : Set R.space)ᶜ
  have a : CompactAnalyticParts R W := by
    intro C sub v t
    by_contra b
    obtain ⟨x,hx,g⟩ := u C (sub.trans (bad_singular R)) v t b
    exact sub hx g
  exact ByDimension.resolve h r (fun x _ v => not_not.mp v) a

theorem crossing_off_compact (h : IsComplexSpace R) (r : Reduced R)
    (c : IsCompact K) (g : ∀ x ∈ singular R, x ∉ K → LocalPresentation R x) :
    OrderedResolution R :=
  ByDimension.resolve h r g fun _ l v _ => c.of_isClosed_subset (analytic_closed v) l

theorem crossing_off_components (h : IsComplexSpace R) (r : Reduced R)
    (c : ∀ x ∈ W, IsCompact (closure (connectedComponentIn W x)))
    (g : ∀ x ∈ singular R, x ∉ W → LocalPresentation R x) : OrderedResolution R :=
  ByDimension.resolve h r g (CompactAnalyticParts.of_components c)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
