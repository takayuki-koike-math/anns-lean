module

public import ANNS.ChapterII.LocalDRIntegrationChoice
public import ANNS.ChapterII.LocalDRIntegrationClass

/-! # ANNS II.3.65, II.3.73. Independence of the exhaustion on compactly supported cohomology. -/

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

namespace Supported
open BundleConnection.Primal MeasureTheory

variable (L : CompactExhaustion M)

theorem formula73_independent (q : ℕ) :
    formula73 c hc A O K q = formula73 c hc A O L q := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := classOf_surjective c hc A q x
  rw [formula73_representative,formula73_representative,integrateCycle_independent c hc A O K L]

theorem example_3_73_currents_independent (q : ℕ) :
    example_3_73_currents c hc A O K q = example_3_73_currents c hc A O L q := by
  apply LinearEquiv.ext
  intro x
  have e := DFunLike.congr_fun (formula73_independent c hc A O K L q)
    (example_3_73_forms c hc A q x)
  rwa [formula73,formula73,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply] at e

end Supported

end ANNS.ChapterII.LocalDeRham
