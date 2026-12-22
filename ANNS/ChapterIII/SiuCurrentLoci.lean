module

public import ANNS.ChapterIII.SiuGenericLevels
public import ANNS.ChapterIII.SiuViaLocalPotentials

/-! # ANNS III.2.103. Positive closed (1,1)-currents in arbitrary dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.AnalyticGeometry Atlas.Potential
open AnalyticGeometry.Integration AnalyticGeometry.Siu
open Reduction Modification Resolution Dimension LocRingSpC
open Source ManifoldExteriorDerivative
open _root_.ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent (Family Terms)
open _root_.ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil (Component)
open scoped ENat Topology Manifold ContDiff Classical ComplexOrder
variable {R : LocRingSpC} {n : ℕ} {c : ℝ}
    {h : IsComplexManifold R} {a : h.chart.atlas.Pure n}
    {C : Centers h a} {K : CompactExhaustion R.space}
    {T : Current h a C K} {S : Global h.chart.atlas}

/-- The class of potentials is constructed by III.2.118. The representation
uses the actual current on tests, and the loci are analytic in R itself. -/
theorem theorem_2_103_loci (ht : Positive h a C K T) :
    ∃! S, Represents h a C K T S ∧ ∀ c : ℝ, 0 < c →
      IsClosed (level S c) ∧ AnalyticSubset R (level S c) ∧
        1 ≤ Codimension.codim R (level S c) := by
  obtain ⟨S,hS,huniq⟩ := unique_potential ht
  exact ⟨S,⟨hS,fun _ hc => manifold_loci (h := h) a (positive_dimension ht) S hc⟩,
    fun _ hy => huniq _ hy.1⟩

theorem theorem_2_103_terms {F : Family h a C K ((n-1)*2)}
    (ht : Positive h a C K T) (hf : Terms h a C K F) : Result h a C K T :=
  with_given_terms (analytic_input h a C K) ht hf

/-- Only the existence of integration sources for prime divisors of the
given space is used here, with no simultaneous resolution requirement. -/
theorem theorem_2_103_sources (ht : Positive h a C K T)
    (hsrc : ∀ P : Component R, Nonempty (Source R P.val)) : Result h a C K T := by
  obtain ⟨_,hf⟩ := DivisorCurrent.family_of h a C K hsrc
  exact theorem_2_103_terms ht hf

theorem theorem_2_103_smooth (ht : Positive h a C K T)
    (hp : ∀ P : Component R, IsComplexManifold (subspace R P.val)) :
    Result h a C K T :=
  smooth_primes (analytic_input h a C K) ht hp

theorem theorem_2_103_general (input : DesingularizationInput)
    (ht : Positive h a C K T) : Result h a C K T :=
  theorem_2_103_of_analyticity input (analytic_input h a C K) ht

end ANNS.ChapterIII.SiuLevels
