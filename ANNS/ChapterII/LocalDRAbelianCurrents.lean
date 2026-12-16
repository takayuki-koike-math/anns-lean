module

public import ANNS.ChapterII.LocalDRAbelianForms
public import ANNS.ChapterII.LocalDRCechCurrents
public import ANNS.ChapterII.LocalDRForgetCurrents

/-! # ANNS II.3.65, II.3.73. Integration and restriction of currents from derived functors on abelian sheaves. -/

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
open OrderedCech
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough
local notation "PS" => Parallel.sheaf c hc A
local notation "AHc" => AbelianSupports.H (Supports.compact M)

def example_3_73_abelian_currents (q : ℕ) :
    (AHc q).obj PS ≃+ CompactGeometric c hc A q :=
  (parallelCompact c hc A q).symm.trans (example_3_73_currents c hc A O K q).toAddEquiv

theorem abelian_integration (q : ℕ) (x : (AHc q).obj PS) :
    example_3_73_abelian_currents c hc A O K q x =
      formula73 c hc A O K q (example_3_73_abelian c hc A q x) := by
  let y := (parallelCompact c hc A q).symm x
  change example_3_73_currents c hc A O K q y =
    formula73 c hc A O K q (example_3_73_forms c hc A q y)
  rw [formula73,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem abelian_forget_currents (q : ℕ) (x : (AHc q).obj PS) :
    example_3_83_currents c hc A O K q
        ((AbelianSupports.discardExt (Supports.compact M) q).app PS x) =
      forgetCurrents c hc A K q (example_3_73_abelian_currents c hc A O K q x) := by
  rw [example_3_83_current_compare,abelian_forget_forms,abelian_integration,
    forget_integration]

end ANNS.ChapterII.LocalDeRham
