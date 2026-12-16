module

public import ANNS.ChapterII.LocalDRScalarCurrentIso
public import ANNS.ChapterII.LocalDRScalarCompact
public import ANNS.ChapterII.LocalDRFormula73

/-! # ANNS II.3.65, II.3.73. Fixed-frame compact supports in the scalar complexes, including the current signs. -/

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
    [Group B] [TopologicalSpace B] [DistribMulAction B (Fin 1 → ℂ)]
    [SMulCommClass B ℂ (Fin 1 → ℂ)] [ContinuousSMul B (Fin 1 → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open NativeIdentityFlat Bundle
variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

variable (L : CompactExhaustion M)

def scalarCompactCurrents (q : ℕ) :
    (Hc M q).obj (constants M) ≃ₗ[ℂ] ManifoldCompactCurrent.IntegerCohomology D n q :=
  ((Hc M q).mapIso (identityFrameIso c hc A ht)).toLinearEquiv.trans
    ((example_3_73_currents c hc A O K q).trans (ScalarDual.full c hc A ht D n q).symm)

def formula73_scalar (q : ℕ) :
    ManifoldCompactDeRham.Cohomology D L q ≃ₗ[ℂ] ManifoldCompactCurrent.IntegerCohomology D n q :=
  (scalarCompactEquiv c hc A ht D L q).symm.trans
    ((formula73 c hc A O K q).trans (ScalarDual.full c hc A ht D n q).symm)

theorem formula73_scalar_apply (q : ℕ) (x : (Hc M q).obj (constants M)) :
    formula73_scalar c hc A O K ht D L q (scalarCompact c hc A ht D L q x) =
      scalarCompactCurrents c hc A O K ht D q x := by
  simp only [formula73_scalar,scalarCompact,frameCompact,identityFrameIso,
    scalarCompactCurrents,formula73,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem formula73_scalar_integration (q : ℕ) (x : CompactDeRham c hc A q) :
    compactCurrentComparison c hc A q (ScalarDual.full c hc A ht D n q
      (formula73_scalar c hc A O K ht D L q (scalarCompactEquiv c hc A ht D L q x))) =
    (integration c hc A O K).inducedCompact q ((compactFormComparison c hc A q).symm x) := by
  rw [formula73_scalar,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,formula73_apply]

end ANNS.ChapterII.LocalDeRham
