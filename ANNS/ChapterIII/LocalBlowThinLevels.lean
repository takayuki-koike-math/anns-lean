module

public import ANNS.ChapterIII.LocalBlowDimensionTest
public import Mathlib.Topology.Separation.CompletelyRegular

/-! # ANNS III.2.72. Exceptional levels of continuous maps with compact fibers -/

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
open Monomial.Separation Parallel Monomial.LocalCrossing

variable {E : Type} [TopologicalSpace E] {D : Set E}

/-- Only the fibers over the exceptional values have to be compact. -/
theorem compact_parts_of_levels (f : R.space → E) (c : Continuous f)
    (d : IsTotallyDisconnected D) (k : ∀ t ∈ D, IsCompact (f ⁻¹' {t})) :
    CompactAnalyticParts R (f ⁻¹' D) := by
  intro C u v h
  have b := d (f '' C) (image_subset_iff.mpr u) (h.image _ c.continuousOn).isPreconnected
  obtain ⟨x,hx⟩ := h.nonempty
  exact (k _ (u hx)).of_isClosed_subset (analytic_closed v)
    fun y hy => b (mem_image_of_mem f hy) (mem_image_of_mem f hx)

/-- No uniform bound on local dimension and no discreteness of the
exceptional levels in the base are assumed. -/
theorem crossing_levels (h : IsComplexSpace R) (r : Reduced R) (f : R.space → E)
    (c : Continuous f) (d : IsTotallyDisconnected D) (k : ∀ t ∈ D, IsCompact (f ⁻¹' {t}))
    (g : ∀ x ∈ singular R, f x ∉ D → LocalPresentation R x) :
    OrderedResolution R :=
  ByDimension.resolve (W:=f ⁻¹' D) h r g (compact_parts_of_levels f c d k)

theorem crossing_countable_levels [T35Space E] (h : IsComplexSpace R) (r : Reduced R)
    (f : R.space → E) (c : Continuous f) (d : D.Countable)
    (k : ∀ t ∈ D, IsCompact (f ⁻¹' {t}))
    (g : ∀ x ∈ singular R, f x ∉ D → LocalPresentation R x) :
    OrderedResolution R :=
  crossing_levels h r f c d.isTotallyDisconnected k g

theorem crossing_off_countable (h : IsComplexSpace R) (r : Reduced R)
    (a : W.Countable) (g : ∀ x ∈ singular R, x ∉ W → LocalPresentation R x) :
    OrderedResolution R := by
  have := h.hausdorff
  have := h.countable
  have := remark_2_30 h
  exact crossing_countable_levels h r id continuous_id a (fun _ _ => isCompact_singleton) g

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
