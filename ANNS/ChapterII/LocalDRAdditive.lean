module

public import ANNS.ChapterII.LocalDRIntegration
public import ANNS.ChapterII.UnderlyingResolution

/-! # ANNS II.3.66. Both augmented complexes remain acyclic resolutions of the abelian sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

attribute [local instance] OrderedCech.has_ext
section Forms

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

theorem remark_3_66_forms :
    Underlying.Resolution (Underlying.additiveComplex (forms c hc A).K)
      ((Underlying.forgetAb (Coeff M)).map (forms c hc A).ι) :=
  Underlying.resolution (smooth_term_acyclic 𝓘(ℝ,E) M ⊤ (forms_resolution c hc A))

end Forms
section Currents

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

theorem remark_3_66_currents :
    Underlying.Resolution (Underlying.additiveComplex (currents c hc A).K)
      ((Underlying.forgetAb (Coeff M)).map (integration c hc A O K).aug) :=
  Underlying.resolution (smooth_term_acyclic 𝓘(ℝ,Fin n → ℝ) M ⊤
    (currents_resolution c hc A O K))

end Currents

end ANNS.ChapterII.LocalDeRham
