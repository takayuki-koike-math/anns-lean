module

public import ANNS.ChapterII.RelativeTestSheaf
public import ANNS.ChapterII.RelativeIntegration

/-! # ANNS II.3.73–74. The current comparison, the signed boundary and the Chapter I tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open CompactMV
namespace Relative
variable {U V : Opens M}

def testCurrents (U : Opens M) (q : ℕ) :
    testH c hc A U q ≃ₗ[ℂ] Hcurr c hc A U q :=
  (fromTests c hc A U q).trans (integrate c hc A O K U q)

theorem testCurrents_sheaf (U : Opens M) (q : ℕ)
    (x : (Hs (withinOpen U) q).obj (flatSheaf c hc A)) :
    testCurrents c hc A O K U q (sheafTests c hc A U q x) = sheafCurrents c hc A O K U q x := by
  rw [testCurrents,LinearEquiv.trans_apply,sheafTests_apply,integrate_sheaf]

theorem testCurrents_extend (i : U ≤ V) (q : ℕ) (x : testH c hc A U q) :
    testCurrents c hc A O K V q (extendTests c hc A i q x) =
      (currents c hc A).extend i q (testCurrents c hc A O K U q x) := by
  rw [testCurrents,testCurrents,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    fromTests_extend,integrate_extend]

theorem testCurrents_boundary (h : U ⊔ V = ⊤) (q : ℕ) (x : testH c hc A (U ⊔ V) q) :
    currBoundary c hc A O K h q
      (formula73 c hc A O K q
        (bidualComparison c hc A q (extendTests c hc A le_top q x))) =
      testCurrents c hc A O K (U ⊓ V) (q+1) (testBoundary c hc A U V q x) := by
  rw [bidual_extend,integrate_boundary,test_boundary c hc A h]
  rfl

end Relative

end ANNS.ChapterII.LocalDeRham
