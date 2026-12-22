module

public import ANNS.ChapterIII.SiuLevelAtlas
public import ANNS.ChapterIII.SiuAnalyticInputs

/-! # ANNS III.2.103. Closed analytic upper levels in the original ringed space, with positive codimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2540000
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

theorem manifold_level (a : h.chart.atlas.Pure n) (hn : 0 < n)
    (S : Global h.chart.atlas) (hc : 0 < c) : AnalyticSubset R (level S c) :=
  analytic_preimage ((atlas_iff _).mpr (atlas_analytic a hn S hc)) h.chart.identification.inv

/-- This is the first assertion of the theorem, independently of the
existence of any global resolution or integration current. -/
theorem manifold_loci (a : h.chart.atlas.Pure n) (hn : 0 < n)
    (S : Global h.chart.atlas) (hc : 0 < c) :
    IsClosed (level S c) ∧ AnalyticSubset R (level S c) ∧ 1 ≤ Codimension.codim R (level S c) := by
  have hl := manifold_level (h := h) a hn S hc
  exact ⟨level_closed a hn S c,hl,codim_global h hl (level_interior a hn S hc)⟩

theorem all_levels (a : h.chart.atlas.Pure n) (hn : 0 < n) (S : Global h.chart.atlas) :
    AnalyticLevels R (currentNumber S) :=
  fun _ hc => manifold_level (h := h) a hn S hc

/-- The input used in the existing prime removal and summation arguments. -/
theorem analytic_input (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) :
    AnalyticInput h a C K := by
  intro T S ht _ q hq
  have hn : 0 < n := by
    have := ht.pure.1
    omega
  exact manifold_level (h := h) a hn S (Rat.cast_pos.mpr hq)

end ANNS.ChapterIII.SiuLevels
