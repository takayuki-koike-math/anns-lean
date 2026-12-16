module

public import ANNS.ChapterII.FrameGaugeTestSquare
public import ANNS.ChapterII.FrameGaugeForget
public import ANNS.ChapterII.FrameGaugeFormula
public import ANNS.ChapterII.LocalDRForgetGeometric

/-! # ANNS II.3.65, II.3.73. Restriction of scalar currents and period comparison in an arbitrary flat frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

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
variable (g : c.LocalFlatGauge ⊤)
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open NativeIdentityCanonical
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 (Fin n → ℝ)
local notation "ht₀" => transitions M 1

variable (L : CompactExhaustion M)

theorem forget_test (q : ℕ) (x : ManifoldCompactCurrent.IntegerCohomology D n q) :
    forgetCurrents c hc A K q (Tests.full c hc A g D n q x) =
      Tests.lf c hc A g D K n q (ScalarRestriction.forget D K n q x) := by
  rw [forgetCurrents_eq_map]
  exact Tests.forget_class c hc A g D K n q x

theorem forget_formula (q : ℕ) (x : ManifoldCompactDeRham.Cohomology D L q) :
    ScalarRestriction.forget D K n q (formula73_scalar c hc A O K g D L q x) =
      formula86 c hc A O K g D q (ManifoldCompactDeRham.forget D L q x) := by
  obtain ⟨y,rfl⟩ := (compactH c hc A g D L q).surjective x
  apply (Tests.lf c hc A g D K n q).injective
  rw [← forget_test,forget_forms,formula73_scalar,formula86]
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,
    forget_integration]

theorem forget_scalar_currents (q : ℕ) (x : (Hc M q).obj (constants M)) :
    ScalarRestriction.forget D K n q (scalarCompactCurrents c hc A O K g D q x) =
      scalarCurrents c hc A O K g D q ((forgetSupport M q).app (constants M) x) := by
  rw [← formula73_scalar_apply c hc A O K g D K,forget_formula,forget_scalar,formula86_apply]

theorem forget_formula_period (q : ℕ) (x : ManifoldCompactDeRham.Cohomology D L q) :
    ScalarRestriction.forget D K n q (formula73_scalar c hc A O K g D L q x) =
      formula86_currents c hc A O K g D q (SmoothSingular.ordinaryPeriodCohomology D q
        (ManifoldCompactDeRham.forget D L q x)) := by
  rw [forget_formula,formula86_currents,LinearEquiv.trans_apply,
    ← formula86_period c₀ hc₀ A₀ ht₀ D,LinearEquiv.apply_symm_apply]

end ANNS.ChapterII.LocalDeRham.Gauge
