module

public import ANNS.ChapterII.LocalDRGlobalCech
public import ANNS.ChapterII.LocalDRFormula85

/-! # ANNS II.3.82–83. Parallel sections and the signed current group. -/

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

open OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
local notation "PS" => OrderedCech.Parallel.sheaf c hc A

def example_3_83_currents (q : ℕ) :
    Hs PS q ≃+ Geometric c hc A K q :=
  (parallelCohomology c hc A q).symm.trans (example_3_65_currents c hc A O K q).toAddEquiv

theorem example_3_83_current_compare (q : ℕ) (z : Hs PS q) :
    example_3_83_currents c hc A O K q z =
      formula85 c hc A O K q (example_3_83 c hc A q z) := by
  obtain ⟨x,rfl⟩ := (parallelCohomology c hc A q).surjective z
  rw [example_3_83_sections,formula85,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    example_3_83_currents,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

theorem example_3_83_chain (q p : ℕ) (h : q+p=n) (z : Global PS q) :
    example_3_83_currents c hc A O K q (globalMap PS q z) =
      globalGeometricCohomologyMap c hc A O K q p h (example_3_83_cech c hc A q z) := by
  rw [example_3_83_current_compare,example_3_83_compare,formula85_apply c hc A O K q p h]

end ANNS.ChapterII.LocalDeRham
