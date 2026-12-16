module

public import ANNS.ChapterII.TopologicalComparisonParallel
public import ANNS.ChapterII.TopologicalComparisonQuotient

/-! # ANNS II.3.83. The parallel-section complex of I.8.54 as a sheaf Čech complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.OrderedCech.Parallel
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {ι : Type} (U : ι → Opens M)

open Comparison

def bundleCochains (n : ℕ) :
    parallelCochains c hc A U n ≃+ Comparison.A (sheaf c hc A) U n where
  toFun a t := ⟨a.val t,congrFun a.property t⟩
  invFun b := ⟨fun t ↦ (b t).val,funext fun t ↦ (b t).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem bundleCochains_d (n : ℕ) (a : parallelCochains c hc A U n) :
    bundleCochains c hc A U (n+1) (parallelCoboundary c hc A U n a) =
      d (sheaf c hc A) U n (bundleCochains c hc A U n a) := by
  funext t
  apply Subtype.ext
  let e := (sectionGroup c hc A (intersection U t)).subtype.toAddMonoidHom
  change NativeCechForms.coboundary A U 0 n a.val t =
    e (OrderedCech.coboundary (sheaf c hc A).obj U n (bundleCochains c hc A U n a) t)
  rw [OrderedCech.coboundary_apply,NativeCechForms.coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

end ANNS.ChapterII.OrderedCech.Parallel
