module

public import ANNS.ChapterIII.LocalBlowIntrinsic

/-! # ANNS III.2.71–72. Resolution with no analyticity assumption on the exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1070000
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

theorem NCOff.enlarge (v : NCOff R W n) (l : W ⊆ C) : NCOff R C n :=
  fun x hx e => v x hx (fun a => e (l a))

theorem NCOff.advance (v : NCOff R W (n+1)) (p : Over π (iterSing R (n+1)))
    (s : Stage ψ (strict π (iterSing R (n+1)) (iterSing R n))) :
    NCOff N ((ψ ≫ π).val.base ⁻¹' W) n :=
  (lower_bounded p s).enlarge (preimage_mono fun _ hx =>
    Classical.byContradiction fun e => hx (v.outside_bound p.target p.targetReduced e))

/-- An arbitrary set W may serve as the exceptional set. The only
compactness requirement is on connected closed analytic subsets
contained in W. It need not itself be analytic or closed. -/
theorem NCOff.resolve_parts (v : NCOff R W n)
    (h : IsComplexSpace R) (hr : Reduced R) (a : CompactAnalyticParts R W)
    (z : AnalyticSubset R Z) (d : Dense Zᶜ) (l : singular R ⊆ Z) :
    ResolvedIn R Z n := by
  induction n generalizing R with
  | zero =>
    have t := a.split h (v.iter_subset h hr) (iterSing_analytic h 0)
    exact t.last h hr (SingularLocus.analytic h) d l Subset.rfl
  | succ n ih =>
    have q := iterSing_analytic h (n+1)
    have t := a.split h (v.iter_subset h hr) q
    apply t.advance h hr q ((iterSing_sub h (n+1)).trans l)
      z d ((iterSing_sub h n).trans l) (iterSing_analytic h n) (smooth_outside_next h n)
    intro G N π ψ p s m _
    exact ih (v.advance p s) m.source m.sourceReduced (a.pull _ m.source h m.proper)
      (analytic_preimage z _) m.dense (by
        intro x hx
        by_contra e
        exact e (l ((LocalCrossing.singular_off m e).mp hx)))

theorem NCOff.parts (v : NCOff R W n) (h : IsComplexSpace R) (hr : Reduced R)
    (a : CompactAnalyticParts R W) : ResolvedIn R (singular R) n :=
  v.resolve_parts h hr a (SingularLocus.analytic h) (dense_outside h hr) Subset.rfl

theorem NCOff.relatively_compact (v : NCOff R W n) (h : IsComplexSpace R) (hr : Reduced R)
    (a : ∀ x ∈ W, IsCompact (closure (connectedComponentIn W x))) :
    ResolvedIn R (singular R) n :=
  v.parts h hr (CompactAnalyticParts.of_components a)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
