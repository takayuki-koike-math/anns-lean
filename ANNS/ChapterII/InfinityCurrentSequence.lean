module

public import ANNS.ChapterII.InfinityCurrents
public import ANNS.ChapterII.InfinityTransport

/-! # ANNS II.3.72–73. Long exact sequence at infinity for currents with flat coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.OpenFlat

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

open Diagram
set_option maxRecDepth 4096
variable {U V W : Opens M}
open CompactSequence (outside reverse)

theorem proposition_3_72_currents :
    Function.Injective (forgetCurrents c hc A K 0) ∧ ∀ q : ℕ,
    Function.Exact (forgetCurrents c hc A K q) (currentGerm c hc A K q) ∧
    Function.Exact (currentGerm c hc A K q) (currentBoundary c hc A O K q) ∧
    Function.Exact (currentBoundary c hc A O K q) (forgetCurrents c hc A K (q+1)) := by
  refine ⟨injective_comparison (example_3_73_currents c hc A O K 0) (example_3_65_currents c hc A O K 0)
    _ (fun a ↦ (forget_currents c hc A O K 0 a).symm),fun q ↦ ?_⟩
  exact ⟨exact_comparison q (example_3_73_currents c hc A O K q)
      (example_3_65_currents c hc A O K q) (currentsAtInfinity c hc A O K q)
      _ _ (fun a ↦ (forget_currents c hc A O K q a).symm) (currentGerm_compare c hc A O K q),
    exact_end q (example_3_65_currents c hc A O K q)
      (currentsAtInfinity c hc A O K q) (example_3_73_currents c hc A O K (q+1))
      _ _ (currentGerm_compare c hc A O K q) (currentBoundary_compare c hc A O K q),
    exact_compact q (currentsAtInfinity c hc A O K q)
      (example_3_73_currents c hc A O K (q+1)) (example_3_65_currents c hc A O K (q+1))
      _ _ (currentBoundary_compare c hc A O K q) (fun a ↦ (forget_currents c hc A O K (q+1) a).symm)⟩

end ANNS.ChapterII.LocalDeRham.OpenFlat
