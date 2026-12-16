module

public import ANNS.ChapterII.LocalDRVectorForms
public import ANNS.ChapterII.LocalDRForgetCurrents

/-! # ANNS II.3.65, II.3.73. Current cohomology and signed integration in the category of sheaves of vector spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Vector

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

def ordinaryCurrents (q : ℕ) :
    (ordinaryGroup M q).obj (sheaf M (flatSheaf c hc A)) ≃ₗ[ℂ] Geometric c hc A K q :=
  ((ordinary M q).app (flatSheaf c hc A)).toLinearEquiv.symm.trans (example_3_65_currents c hc A O K q)

theorem integration_85 (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    ordinaryCurrents c hc A O K q ((ordinaryForms c hc A q).symm x) = formula85 c hc A O K q x := by
  let e := ((ordinary M q).app (flatSheaf c hc A)).toLinearEquiv
  change example_3_65_currents c hc A O K q
    (e.symm (e ((example_3_65_forms c hc A q).symm x))) = _
  exact congrArg (example_3_65_currents c hc A O K q) (e.symm_apply_apply _)

def compactCurrents (q : ℕ) :
    (compactGroup M q).obj (sheaf M (flatSheaf c hc A)) ≃ₗ[ℂ] CompactGeometric c hc A q :=
  ((compact M q).app (flatSheaf c hc A)).toLinearEquiv.symm.trans (example_3_73_currents c hc A O K q)

theorem integration_73 (q : ℕ) (x : CompactDeRham c hc A q) :
    compactCurrents c hc A O K q ((compactForms c hc A q).symm x) = formula73 c hc A O K q x := by
  let e := ((compact M q).app (flatSheaf c hc A)).toLinearEquiv
  change example_3_73_currents c hc A O K q
    (e.symm (e ((example_3_73_forms c hc A q).symm x))) = _
  exact congrArg (example_3_73_currents c hc A O K q) (e.symm_apply_apply _)

end ANNS.ChapterII.LocalDeRham.Vector
