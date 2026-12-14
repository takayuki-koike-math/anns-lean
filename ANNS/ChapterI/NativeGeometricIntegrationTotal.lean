module

public import ANNS.ChapterI.NativeGeometricIntegration
public import ANNS.ChapterI.NativePrimalPresheaf
public import ANNS.ChapterI.LinearOpenComplexMaps

/-! # Intrinsic integration acts naturally on the actual Cech total complex

The global comparison square is proved on actual representatives. Both
form and current row exactness are theorems on arbitrary manifold covers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance NativeGeometricIntegrationTotalLocal1 (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationTotalLocal2 (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationTotalLocal3 (U : Opens M) : ∀ p,AddCommGroup (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance
local instance NativeGeometricIntegrationTotalLocal4 (U : Opens M) : ∀ p,Module ℂ (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance

def integrationPresheaf (p : ℕ) : LinearOpenPresheaf.Hom (NativePrimalPresheaf.presheaf A p)
    (NativeGeometricCurrents.presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n p) where
  component U := geometricIntegration c hc A O K U p
  natural U V h α := geometricIntegration_restriction c hc A O K U V h p α

def integrationNonnegativeCohomology (U : Opens M) (p : ℕ) : NativeOpenFlat.Cohomology c hc A U p →ₗ[ℂ]
    NonnegativeCohomology.Cohomology
      (NativeGeometricCurrents.d A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U)
      (NativeGeometricCurrents.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U) p :=
  NonnegativeCohomology.cohomologyMap (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U)
    _ _ (geometricIntegration c hc A O K U) (geometricIntegration_d c hc A O K U) p

variable {κ : Type*} (U : κ → Opens M)

def primalDiagram := LinearOpenComplex.signedDiagram (NativePrimalPresheaf.presheaf A)
  (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
  (fun p W α ↦ NativeOpenFlat.d_square c hc A W p α) U

def integrationDiagramHom : FirstQuadrant.Hom (primalDiagram c hc A U)
    (NativeGeometricCurrents.signedDiagram A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U) :=
  LinearOpenComplex.diagramHom (NativePrimalPresheaf.presheaf A)
    (NativeGeometricCurrents.presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
    (NativeGeometricCurrents.presheafD A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (fun p W α ↦ NativeOpenFlat.d_square c hc A W p α)
    (fun p W T ↦ NativeGeometricCurrents.d_square A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n W p T)
    (integrationPresheaf c hc A O K) (fun p W α ↦ geometricIntegration_d c hc A O K W p α) U

def primalTotalEquiv (p : ℕ) : NativeOpenFlat.Cohomology c hc A (NativeCechForms.ambient U) p ≃ₗ[ℂ]
    (primalDiagram c hc A U).total.Cohomology (primalDiagram c hc A U).d_square p :=
  LinearOpenComplex.globalTotalEquiv (NativePrimalPresheaf.presheaf A)
    (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
    (fun p W α ↦ NativeOpenFlat.d_square c hc A W p α) U
    (NativePrimalPresheaf.presheaf_augmentationExact A U) (NativePrimalPresheaf.presheaf_rows A U) p

theorem integrationTotal_natural (p : ℕ) (x : NativeOpenFlat.Cohomology c hc A (NativeCechForms.ambient U) p) :
    NativeGeometricCurrents.nonnegativeTotalEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U p
      (integrationNonnegativeCohomology c hc A O K (NativeCechForms.ambient U) p x)=
        (integrationDiagramHom c hc A O K U).totalMap p (primalTotalEquiv c hc A U p x) :=
  LinearOpenComplex.globalTotal_natural (NativePrimalPresheaf.presheaf A)
    (NativeGeometricCurrents.presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
    (NativeGeometricCurrents.presheafD A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (fun p W α ↦ NativeOpenFlat.d_square c hc A W p α)
    (fun p W T ↦ NativeGeometricCurrents.d_square A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n W p T)
    (integrationPresheaf c hc A O K) (fun p W α ↦ geometricIntegration_d c hc A O K W p α) U
    (NativePrimalPresheaf.presheaf_augmentationExact A U)
    (NativeGeometricCurrents.presheaf_augmentationExact A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (ManifoldCoverPartition.partition (E := Fin n → ℝ) U))
    (NativePrimalPresheaf.presheaf_rows A U)
    (NativeGeometricCurrents.presheaf_rows A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (ManifoldCoverPartition.partition (E := Fin n → ℝ) U)) p x

theorem integrationNonnegative_bijective_of_total (p : ℕ)
    (h : Bijective ((integrationDiagramHom c hc A O K U).totalMap p)) :
    Bijective (integrationNonnegativeCohomology c hc A O K (NativeCechForms.ambient U) p) :=
  LinearOpenComplex.globalMap_bijective_of_total (NativePrimalPresheaf.presheaf A)
    (NativeGeometricCurrents.presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
    (NativeGeometricCurrents.presheafD A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (fun p W α ↦ NativeOpenFlat.d_square c hc A W p α)
    (fun p W T ↦ NativeGeometricCurrents.d_square A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n W p T)
    (integrationPresheaf c hc A O K) (fun p W α ↦ geometricIntegration_d c hc A O K W p α) U
    (NativePrimalPresheaf.presheaf_augmentationExact A U)
    (NativeGeometricCurrents.presheaf_augmentationExact A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (ManifoldCoverPartition.partition (E := Fin n → ℝ) U))
    (NativePrimalPresheaf.presheaf_rows A U)
    (NativeGeometricCurrents.presheaf_rows A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (ManifoldCoverPartition.partition (E := Fin n → ℝ) U)) p h

end ANNS.NativeFixedIntegration
