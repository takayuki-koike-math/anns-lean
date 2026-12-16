module

public import ANNS.ChapterII.LocalDRForgetForms
public import ANNS.ChapterII.LocalDRScalarCompact
public import ANNS.ChapterII.LocalDRPeriods

/-! # ANNS II.3.65, II.3.73. Compactly supported scalar classes and their ordinary periods. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

open NativeIdentityFlat Bundle
variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (L : CompactExhaustion M)


theorem forget_frame (s : (forms c hc A).Frame) (q : ℕ) (x : (Hc M q).obj (constants M)) :
    forgetForms c hc A q (frameCompact c hc A s q x) =
      frameOrdinary c hc A s q ((forgetSupport M q).app (constants M) x) := by
  rw [frameCompact,frameOrdinary,LinearEquiv.trans_apply,LinearEquiv.trans_apply,← forget_forms]
  exact congrArg (example_3_65_forms c hc A q)
    (ConcreteCategory.congr_hom ((forgetSupport M q).naturality (frameIso c hc A s).hom) x)

theorem forget_scalar_forms (q : ℕ) (x : CompactDeRham c hc A q) :
    ManifoldCompactDeRham.forget D L q (scalarCompactEquiv c hc A ht D L q x) =
      scalarCohomologyEquiv c hc A ht D q (forgetForms c hc A q x) := by
  obtain ⟨y,rfl⟩ := (compactFormComparison c hc A q).surjective x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

theorem forget_scalar (q : ℕ) (x : (Hc M q).obj (constants M)) :
    ManifoldCompactDeRham.forget D L q (scalarCompact c hc A ht D L q x) =
      scalarOrdinary c hc A ht D q ((forgetSupport M q).app (constants M) x) := by
  rw [scalarCompact,LinearEquiv.trans_apply,forget_scalar_forms,forget_frame]
  rfl

theorem forget_period (q : ℕ) (x : (Hc M q).obj (constants M)) :
    constantsSingular c hc A ht D q ((forgetSupport M q).app (constants M) x) =
      SmoothSingular.ordinaryPeriodCohomology D q
        (ManifoldCompactDeRham.forget D L q (scalarCompact c hc A ht D L q x)) := by
  rw [forget_scalar,constantsSingular_period]

end ANNS.ChapterII.LocalDeRham
