module

public import ANNS.ChapterII.FlatSequenceFamilyLift
public import ANNS.ChapterII.FlatSequenceCompactLinearBoundary
public import ANNS.ChapterII.FlatSequenceCycles

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The family comparison on native compactly supported forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal OrderedCech
open Filter Topology
open scoped ContDiff Manifold

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {c : CousinData.Cocycle J M B} (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
open NonnegativeCohomology Realized
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69
attribute [local instance] primalCyclesGroup primalCyclesModule
attribute [local instance] OpenFlat.compactCyclesGroup OpenFlat.compactCyclesModule
set_option maxRecDepth 4096


abbrev ClosedCompact (q : ℕ) := cycles (C := fun p ↦ ↥(Forms.compact A p)) (compactD c hc A) q

abbrev compactClass (q : ℕ) := classOf (C := fun p ↦ ↥(Forms.compact A p))
  (compactD c hc A) (compactD_square c hc A) q

def asCompact {q : ℕ} (w : ClosedCompact hc A q) : cycles (forms c hc A).δc q :=
  ⟨(Forms.compactEquiv A q).symm w.val,by
    apply (Forms.compactEquiv A (q+1)).injective
    rw [map_zero]
    exact w.property⟩

theorem compact_class (q : ℕ) (w : ClosedCompact hc A q) :
    compactFormComparison c hc A q
      (classOf (forms c hc A).δc (forms c hc A).sqc q (asCompact hc A w)) =
        compactClass hc A q w := rfl

theorem compact_comparison (hΦ : (Supports.compact M).Enlarges) (q : ℕ)
    (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf c hc A))
    (w : ClosedCompact hc A q) :
    example_3_73_abelian c hc A q x = compactClass hc A q w ↔
    familyComparison (forms c hc A) (forms_primitives c hc A) (parallelIso c hc A)
      (Supports.compact M) hΦ q x =
      classOf (forms c hc A).δc (forms c hc A).sqc q (asCompact hc A w) := by
  rw [← (compactFormComparison c hc A q).injective.eq_iff
    (a := familyComparison (forms c hc A) (forms_primitives c hc A) (parallelIso c hc A)
      (Supports.compact M) hΦ q x)]
  rfl

end ANNS.ChapterII.LocalDeRham.LinearPull
