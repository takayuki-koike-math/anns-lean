module

public import ANNS.ChapterII.UnderlyingGlobal
public import ANNS.ChapterII.LocalDRParallel
public import ANNS.ChapterII.LocalDRDeRham

/-! # ANNS II.3.65, II.3.73. Example II.3.83 from the local resolutions, with no good-cover hypothesis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open OrderedCech
attribute [local instance] OrderedCech.has_ext

def parallelCohomology (q : ℕ) :
    (H M q).obj (flatSheaf c hc A) ≃+ Comparison.Hs (Parallel.sheaf c hc A) q :=
  Underlying.via (flatSheaf c hc A) (parallelIso c hc A) q

def example_3_83 (q : ℕ) :
    Comparison.Hs (Parallel.sheaf c hc A) q ≃+ FlatPrimalDeRham.Cohomology c hc A q :=
  (parallelCohomology c hc A q).symm.trans (example_3_65_forms c hc A q).toAddEquiv

def example_3_83_cech (q : ℕ) :
    Comparison.Global (Parallel.sheaf c hc A) q ≃+ FlatPrimalDeRham.Cohomology c hc A q := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact (Underlying.fromGlobal _ q).trans (example_3_83 c hc A q)

theorem example_3_83_compare (q : ℕ) (z : Comparison.Global (Parallel.sheaf c hc A) q) :
    example_3_83_cech c hc A q z =
      example_3_83 c hc A q (Comparison.globalMap (Parallel.sheaf c hc A) q z) := rfl

theorem example_3_83_leg {ι : Type} {U : ι → Opens M} (h : iSup U = ⊤) (q : ℕ)
    (z : Comparison.Hc (Parallel.sheaf c hc A) U q) :
    example_3_83_cech c hc A q (leg (Parallel.sheaf c hc A).obj q h z) =
      example_3_83 c hc A q (Comparison.kappa (Parallel.sheaf c hc A) q h z) := by
  rw [example_3_83_compare,Comparison.global_apply]

theorem example_3_83_sections (q : ℕ) (z : (H M q).obj (flatSheaf c hc A)) :
    example_3_83 c hc A q (parallelCohomology c hc A q z) = example_3_65_forms c hc A q z := by
  rw [example_3_83,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

end ANNS.ChapterII.LocalDeRham
