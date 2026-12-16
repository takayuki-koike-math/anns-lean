module

public import ANNS.ChapterII.LocalDRFlat
public import ANNS.ChapterII.LocalDRTestMultiply
public import ANNS.ChapterI.NativeGeometricIntegrationTotal

/-! # ANNS II.3.65, II.3.73. The geometric current complex and integration on the level of sheaves. -/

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

open NativeGeometricCurrents

def currentWeights (q : ℕ) : Weights (Fin n → ℝ) (presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n q) := by
  have h : Glues (presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n q) :=
    glues_of_augmentation _ (fun U ↦ presheaf_augmentationExact A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U
        (ManifoldCoverPartition.partition (E := Fin n → ℝ) U) q)
  by_cases hq : q ≤ n
  · exact (OpenCurrents.weights (A.formCover (Fin (n-q)))).pullback
      (presheafObjectIso A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n (n-q) q (by omega)) h
  · exact Weights.empty _ h (fun U ↦ space_above A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U q (by omega))

def currents : Diagram (Fin n → ℝ) M where
  P := presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n
  w := currentWeights c hc A
  d := presheafD A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n
  square p U := d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p

def integration : (forms c hc A).Morphism (currents c hc A) where
  f := integrationPresheaf c hc A O K
  comm p U α := (geometricIntegration_d c hc A O K U p α).symm

end ANNS.ChapterII.LocalDeRham
