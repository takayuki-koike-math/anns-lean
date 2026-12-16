module

public import ANNS.ChapterII.FrameGaugeCompare
public import ANNS.ChapterII.LocalDRScalarForget

/-! # ANNS II.3.65, II.3.73. A parallel line gauge respects the ordinary class of a supported form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc)) (g : c.LocalFlatGauge ⊤)

open NativeIdentityCanonical NativeIdentityFlat Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

variable (L : CompactExhaustion M)

theorem forget_forms (q : ℕ) (x : CompactDeRham c hc A q) :
    ManifoldCompactDeRham.forget D L q (compactH c hc A g D L q x) =
      scalarH c hc A g D q (forgetForms c hc A q x) := by
  obtain ⟨z,rfl⟩ := (frameCompact c hc A (frame c hc A g) q).surjective x
  rw [compact,forget_scalar,forget_frame,ordinary]

theorem period_after_forget (q : ℕ) (x : CompactDeRham c hc A q) :
    SmoothSingular.ordinaryPeriodCohomology D q
        (ManifoldCompactDeRham.forget D L q (compactH c hc A g D L q x)) =
      (formula86_forms c₀ hc₀ A₀ ht₀ D q).symm
        (scalarH c hc A g D q (forgetForms c hc A q x)) := by
  rw [forget_forms,formula86_period]

theorem forget_compact_frame (q : ℕ) (x : (Hc M q).obj (constants M)) :
    scalarH c hc A g D q
        (forgetForms c hc A q (frameCompact c hc A (frame c hc A g) q x)) =
      scalarOrdinary c₀ hc₀ A₀ ht₀ D q ((forgetSupport M q).app (constants M) x) := by
  rw [forget_frame,ordinary]

end ANNS.ChapterII.LocalDeRham.Gauge
