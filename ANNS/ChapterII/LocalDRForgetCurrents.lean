module

public import ANNS.ChapterII.LocalDRForgetForms
public import ANNS.ChapterII.LocalDRFormula73
public import ANNS.ChapterII.LocalDRFormula85

/-! # ANNS II.3.65, II.3.73. The derived, de Rham and current squares for the map forgetting supports. -/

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

/-- Restrict a functional on all smooth forms to test forms, then take cohomology. -/
def forgetCurrents (q : ℕ) : CompactGeometric c hc A q →ₗ[ℂ] Geometric c hc A K q :=
  (currentComparison c hc A K q).toLinearMap.comp
    (((currents c hc A).forget q).comp (compactCurrentComparison c hc A q).toLinearMap)

theorem forget_currents (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    example_3_65_currents c hc A O K q ((forgetSupport M q).app (flatSheaf c hc A) x) =
      forgetCurrents c hc A K q (example_3_73_currents c hc A O K q x) := by
  apply congrArg (currentComparison c hc A K q)
  exact ((currents c hc A).forget_comparison (currents_resolution c hc A O K) q x).trans
    (congrArg ((currents c hc A).forget q)
      ((compactCurrentComparison c hc A q).apply_symm_apply (supportedCurrent c hc A O K q x))).symm

theorem forget_integration (q : ℕ) (x : CompactDeRham c hc A q) :
    forgetCurrents c hc A K q (formula73 c hc A O K q x) =
      formula85 c hc A O K q (forgetForms c hc A q x) := by
  obtain ⟨z,rfl⟩ := (example_3_73_forms c hc A q).surjective x
  rw [formula73,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,← forget_currents,
    ← forget_forms,formula85,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem forget_integration_apply (q p : ℕ) (h : q+p=n) (x : CompactDeRham c hc A q) :
    forgetCurrents c hc A K q (formula73 c hc A O K q x) =
      globalGeometricCohomologyMap c hc A O K q p h (forgetForms c hc A q x) := by
  rw [forget_integration,formula85_apply c hc A O K q p h]

end ANNS.ChapterII.LocalDeRham
