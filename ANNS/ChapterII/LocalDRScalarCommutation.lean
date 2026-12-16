module

public import ANNS.ChapterII.LocalDRScalarTestSquare
public import ANNS.ChapterII.LocalDRForgetGeometric
public import ANNS.ChapterII.LocalDRScalarForget
public import ANNS.ChapterII.LocalDRFormula86
public import ANNS.ChapterII.LocalDRScalar73

/-! # ANNS II.3.65, II.3.73. The scalar integration isomorphisms commute with the two literal forgetful maps. -/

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

theorem forget_test (q : ℕ) (x : ManifoldCompactCurrent.IntegerCohomology D n q) :
    forgetCurrents c hc A K q (ScalarDual.full c hc A ht D n q x) =
      ScalarDual.lf c hc A ht D K n q (ScalarRestriction.forget D K n q x) := by
  rw [forgetCurrents_eq_map]
  exact ScalarDual.forget_class c hc A ht D K n q x

theorem forget_formula (q : ℕ) (x : ManifoldCompactDeRham.Cohomology D L q) :
    ScalarRestriction.forget D K n q (formula73_scalar c hc A O K ht D L q x) =
      formula86 c hc A O K ht D q (ManifoldCompactDeRham.forget D L q x) := by
  obtain ⟨y,rfl⟩ := (scalarCompactEquiv c hc A ht D L q).surjective x
  apply (ScalarDual.lf c hc A ht D K n q).injective
  rw [← forget_test,forget_scalar_forms,formula73_scalar,formula86]
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,
    forget_integration]

theorem forget_scalar_currents (q : ℕ) (x : (Hc M q).obj (constants M)) :
    ScalarRestriction.forget D K n q (scalarCompactCurrents c hc A O K ht D q x) =
      scalarCurrents c hc A O K ht D q ((forgetSupport M q).app (constants M) x) := by
  rw [← formula73_scalar_apply c hc A O K ht D K,forget_formula,forget_scalar,formula86_apply]

theorem forget_formula_period (q : ℕ) (x : ManifoldCompactDeRham.Cohomology D L q) :
    ScalarRestriction.forget D K n q (formula73_scalar c hc A O K ht D L q x) =
      formula86_currents c hc A O K ht D q (SmoothSingular.ordinaryPeriodCohomology D q
        (ManifoldCompactDeRham.forget D L q x)) := by
  rw [forget_formula,formula86_currents,LinearEquiv.trans_apply,
    ← formula86_period c hc A ht D,LinearEquiv.apply_symm_apply]

end ANNS.ChapterII.LocalDeRham
