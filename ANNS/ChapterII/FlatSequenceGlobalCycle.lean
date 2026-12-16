module

public import ANNS.ChapterII.FlatSequenceOrdinaryLift
public import ANNS.ChapterII.FlatSequenceCycles

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Recover the global representative from the section comparison. -/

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
set_option maxRecDepth 4096


abbrev Closed (q : ℕ) := cycles (C := fun p ↦ ↥(BundleConnection.Primal.Forms A p))
  (FlatPrimalDeRham.d c hc A) q

def asSection {q : ℕ} (w : Closed hc A q) : cycles (forms c hc A).δ q :=
  ⟨(Open.globalEquiv A q).symm w.val,by
    apply (Open.globalEquiv A (q+1)).injective
    rw [map_zero]
    exact (Open.globalEquiv_d A (c.nativePrimalConnection hc A)
      ((Open.globalEquiv A q).symm w.val)).trans w.property⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem global_class (q : ℕ) (w : Closed hc A q) :
    NativeOpenFlat.topCohomologyEquiv c hc A q
      (classOf (forms c hc A).δ (forms c hc A).sq q (asSection hc A w)) =
        FlatPrimalDeRham.classOf c hc A q w := rfl

theorem global_comparison (q : ℕ) (x : Comparison.Hs (Parallel.sheaf c hc A) q)
    (w : Closed hc A q) :
    example_3_83 c hc A q x = FlatPrimalDeRham.classOf c hc A q w ↔
    extComparison (forms c hc A) (forms_primitives c hc A) (parallelIso c hc A) q x =
      classOf (forms c hc A).δ (forms c hc A).sq q (asSection hc A w) := by
  rw [← (NativeOpenFlat.topCohomologyEquiv c hc A q).injective.eq_iff
    (a := extComparison (forms c hc A) (forms_primitives c hc A) (parallelIso c hc A) q x)]
  rfl

end ANNS.ChapterII.LocalDeRham.LinearPull
