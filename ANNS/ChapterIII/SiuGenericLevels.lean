module

public import ANNS.ChapterIII.SiuIntrinsicLevels

/-! # ANNS III.2.103. Identifying the countable family and the generic coefficients before constructing the current series. -/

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

/-- This description of the index set and the coefficients does not use
desingularization. It applies to every potential class. -/
theorem prime_data (a : h.chart.atlas.Pure n) (hn : 0 < n) (S : Global h.chart.atlas) :
    (Function.support (divisorial h S)).Countable ∧
    (∀ P : Component R, P ∈ Function.support (divisorial h S) ↔
      ∃ c : ℝ, 0 < c ∧ P.val ∈ Components.components R (level S c)) ∧
    (∀ c : ℝ, 0 < c → LocallyFinite
      fun i : {P : Component R // c ≤ divisorial h S P} => i.val.val) ∧
    ∀ P : Component R, divisorial h S P = sInf (currentNumber S '' P.val) ∧
      Generic R P (fun x => currentNumber S x = divisorial h S P) ∧
      Dense {x : P.val | currentNumber S x.val = divisorial h S P} := by
  have hl := all_levels (h := h) a hn S
  rw [support_divisorial h a hn S]
  refine ⟨primes_countable h a hn S hl,fun _ => primes_iff h a hn S,
    fun _ hc => layers_finite h a hn hl hc,?_⟩
  intro P
  have hg := generic_weight (example_2_31_i h) (number_nonneg a hn S) hl P
  exact ⟨rfl,hg,hg.dense (example_2_31_i h)⟩

end ANNS.ChapterIII.SiuLevels
