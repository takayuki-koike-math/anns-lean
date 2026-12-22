module

public import ANNS.ChapterIII.ParallelFibreCriterion

/-! # ANNS III.2.71–72. Normal crossings with no bound on the local dimension or the branch count -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

open Monomial Monomial.Separation Monomial.LocalCrossing AnalyticGeometry.Codimension
variable {W : Set R.space} {c : T ⟶ R}

theorem finite_part (h : IsComplexSpace R) (hr : Reduced R) (g : NC R) (n : ℕ) :
    Desingularizes (R.restrict (dimensionPart (Charts.constant g) n)) n := by
  let U := dimensionPart (Charts.constant g) n
  let i := inclusion R U
  have k := space_out i h
  have b := g.restrict i
  apply b.bound k (ReducedFunctions.reduced_open i hr)
  intro x
  exact (Charts.local_bound b k x).trans
    (Nat.succ_le_succ (dimension_part (Charts.constant g) n x).le)

theorem normal_crossing (h : IsComplexSpace R) (hr : Reduced R) (g : NC R) :
    Resolved R := by
  apply resolve_fibres h hr (locally_constant (Charts.constant g))
  intro n
  exact of_finite (finite_part h hr g n).finite

theorem singular_crossing (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x) : Resolved R :=
  normal_crossing h hr ((singular_iff h hr).mpr g)

theorem hypersurface (hn : Normal R W) : Resolved (vanishing R W).object := by
  have a := Reduction.canonical (example_2_31_i hn.1.1) hn.1.2.1
  exact normal_crossing a.2.1 a.2.2.1 (hypersurface_nc hn)

theorem embedded_nc (h : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hn : Normal R (range c.val.base)) :
    NC T := by
  let J := vanishing R (range c.val.base)
  have a := Reduction.canonical (example_2_31_i hn.1.1) hn.1.2.1
  obtain ⟨e,_⟩ := closed_equiv h hr a.2.1 a.2.2.1 hc J.presentation
    (J.inclusion_range.trans (support_vanishing hn.1.2.1)).symm
  let _ := iso_open e
  exact (hypersurface_nc hn).restrict e.hom

theorem embedded (h : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hn : Normal R (range c.val.base)) :
    Resolved T := normal_crossing h hr (embedded_nc h hr hc hn)

/-- The local representations are needed only at singular points.
No common ambient space, compatible labelling, compactness or numerical bound is assumed. -/
theorem remark_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalPresentation R x) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T ∧ Over π (singular R) ∧
      IsoOver π (smoothOpen R) ∧ Simple T (π.val.base ⁻¹' singular R) ∧
      ∃ t : Tower π (singular R), ∀ U : Opens R.space,
        IsCompact (closure (U : Set R.space)) →
          {k : ℕ | ¬ IsoOver (t.edge k) (preOpen (t.initial k) U)}.Finite :=
  singular_crossing h hr g

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
