module

public import ANNS.ChapterII.LocalDRIntegration
public import ANNS.ChapterI.NativeOpenRegularNaturality

/-! # ANNS II.3.65, II.3.73. Integration as a morphism of sheaf resolutions is independent of the exhaustion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity
open scoped ContDiff Manifold

private theorem maps_equal {M : TopCat.{0}} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace E M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D G : Diagram E M} (f g : D.Morphism G)
    (he : ∀ i U x, (f.f i).component U x = (g.f i).component U x) : f = g := by
  have hg : f.f = g.f := by
    funext i
    have e : (f.f i).component = (g.f i).component :=
      funext fun U ↦ LinearMap.ext (he i U)
    exact LinearOpenPresheaf.Hom.mk.injEq _ _ _ _ |>.mpr e
  exact Diagram.Morphism.mk.injEq _ _ _ _ |>.mpr hg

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

variable (L : CompactExhaustion M)

theorem openIntegration_independent (U : Opens M) (q : ℕ)
    (α : BundleConnection.Primal.Open.Space A U q) :
    geometricIntegration c hc A O K U q α = geometricIntegration c hc A O L U q α := by
  by_cases hq : q ≤ n
  · have h : q+(n-q)=n := by omega
    apply (NativeGeometricCurrents.objectEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (n-q) q (by omega)).injective
    rw [geometricIntegration_object c hc A O K U q (n-q) h,
        geometricIntegration_object c hc A O L U q (n-q) h]
    exact NativeRegularCurrent.openCurrent_change_exhaustion A (orderedBasis n q (n-q) h)
      MeasureTheory.volume O K U L α
  · exact (NativeGeometricCurrents.space_above A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U q (by omega)).elim _ _

theorem integration_independent :
    integration c hc A O K = integration c hc A O L :=
  maps_equal _ _ fun i U x ↦ openIntegration_independent c hc A O K L U i x

end ANNS.ChapterII.LocalDeRham
