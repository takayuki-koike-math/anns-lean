module

public import ANNS.ChapterIII.LocalBlowBounded
public import ANNS.ChapterIII.OkaProperImages

/-! # ANNS III.2.71–72. Compactness tests on analytic subsets and proper inverse images -/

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

/-- Only the closed analytic subsets contained in W will be used as
supports. The set W itself need not be closed or analytic. -/
def CompactAnalyticParts (R : LocRingSpC) (W : Set R.space) : Prop :=
  ∀ ⦃C⦄, C ⊆ W → AnalyticSubset R C → IsConnected C → IsCompact C

theorem CompactAnalyticParts.mono (a : CompactAnalyticParts R W) (c : C ⊆ W) :
    CompactAnalyticParts R C :=
  fun _ e => a (e.trans c)

theorem CompactAnalyticParts.of_components
    (b : ∀ x ∈ W, IsCompact (closure (connectedComponentIn W x))) :
    CompactAnalyticParts R W := by
  intro C sub v t
  obtain ⟨x,hx⟩ := t.nonempty
  exact (b x (sub hx)).of_isClosed_subset (analytic_closed v)
    ((t.isPreconnected.subset_connectedComponentIn hx sub).trans subset_closure)

/-- Remmert's proper mapping theorem passes the compactness test to
every analytic subset upstairs, including subsets of exceptional fibers. -/
theorem CompactAnalyticParts.pull (a : CompactAnalyticParts R W) (π : G ⟶ R)
    (g : IsComplexSpace G) (h : IsComplexSpace R) (p : IsProperMap π.val.base) :
    CompactAnalyticParts G (π.val.base ⁻¹' W) := by
  intro Y sub v t
  have b := a (image_subset_iff.mpr sub) (analytic_proper_image π g h v
    (p.comp (analytic_closed v).isProperMap_subtypeVal)) (t.image _ p.continuous.continuousOn)
  exact (p.isCompact_preimage b).of_isClosed_subset (analytic_closed v) (subset_preimage_image _ _)

/-- Components of analytic sets are analytic, also for a noncompact
analytic set with infinitely many connected components. -/
theorem analytic_component (h : IsComplexSpace R) (v : AnalyticSubset R C) (x : R.space) :
    AnalyticSubset R (connectedComponentIn C x) := by
  have t : IsClosed (connectedComponentIn C x) :=
    closed_component_union h v (connectedComponentIn_subset C x)
      fun _ hx => (connectedComponentIn_eq hx).ge
  apply analytic_all.mpr
  intro y
  by_cases u : y ∈ connectedComponentIn C x
  · have e : setGerm R y (connectedComponentIn C x) = setGerm R y C := by
      apply setGerm_eq.mpr
      have w : y ∈ (C \ connectedComponentIn C x)ᶜ := fun a => a.2 u
      filter_upwards [(closed_except_component h v x).isOpen_compl.mem_nhds w] with z hz
      exact ⟨fun r => connectedComponentIn_subset _ _ r,
        fun r => Classical.byContradiction fun l => hz ⟨r,l⟩⟩
    rw [e]
    exact analytic_germ v y
  have e : setGerm R y (connectedComponentIn C x) = setGerm R y ∅ := by
    apply setGerm_eq.mpr
    filter_upwards [t.isOpen_compl.mem_nhds u] with z hz
    exact ⟨fun r => (hz r).elim,fun r => r.elim⟩
  rw [e]
  exact analytic_germ (empty_analytic R) y

theorem CompactAnalyticParts.split (a : CompactAnalyticParts R W)
    (h : IsComplexSpace R) (c : C ⊆ W) (v : AnalyticSubset R C) : Split R C :=
  Split.of_components h v fun x hx => a ((connectedComponentIn_subset C x).trans c)
    (analytic_component h v x) ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
