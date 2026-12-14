module

public import ANNS.ChapterI.NativeGeometricIntegrationQuotient
public import ANNS.ChapterI.NativeFiniteDiffeomorphicCover
public import ANNS.ChapterI.NonnegativeCohomologyExactness

/-! # Local resolutions for intrinsic integration on actual smooth cube opens

The empty domain is included. Vanishing and the zero-degree comparison are
deduced from the proved local form and LF-current calculations.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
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

local instance NativeIntegrationLocalResolutionsLocal1 (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeIntegrationLocalResolutionsLocal2 (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeIntegrationLocalResolutionsLocal3 (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance NativeIntegrationLocalResolutionsLocal4 (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance
local instance NativeIntegrationLocalResolutionsLocal5 (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance NativeIntegrationLocalResolutionsLocal6 (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance NativeIntegrationLocalResolutionsLocal7 (U : Opens M) : ∀ p,AddCommGroup (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance
local instance NativeIntegrationLocalResolutionsLocal8 (U : Opens M) : ∀ p,Module ℂ (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance
local instance NativeIntegrationLocalResolutionsLocal9 (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance NativeIntegrationLocalResolutionsLocal10 (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance NativeIntegrationLocalResolutionsLocal11 (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance NativeIntegrationLocalResolutionsLocal12 (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance NativeIntegrationLocalResolutionsLocal13 (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

omit [SigmaCompactSpace M] in
theorem geometricSpace_bot (p : ℕ) : Subsingleton (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n ⊥ p) := by
  by_cases hp : p≤n
  · let : Subsingleton (OpenTests A ⊥ (n-p)) := tests_bot_subsingleton c hc A (n-p)
    let : Subsingleton (NativeOpenCurrents.Current A ⊥ (n-p)) :=
      ContinuousDualComplex.current_subsingleton (C := OpenTests A ⊥) (n-p)
    exact (NativeGeometricCurrents.objectEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n ⊥ (n-p) p (by omega)).injective.subsingleton
  · exact NativeGeometricCurrents.space_above A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n ⊥ p (by omega)

omit [T2Space M] [SigmaCompactSpace M] in
theorem primal_positive_of_cube_or_empty (W : Opens M)
    (hW : W=⊥ ∨ HasDiffeomorphicCubeChart c hc A W) (p : ℕ) :
    Subsingleton (NativeOpenFlat.Cohomology c hc A W (p+1)) := by
  rcases hW with rfl | ⟨j,hj,e,he,hi,hs,ht⟩
  · let : Subsingleton (Primal.Open.Space A ⊥ (p+1)) := primal_bot_subsingleton c hc A (p+1)
    infer_instance
  · exact NativeOpenFlat.diffeomorphicCube_positive c hc A W j hj e he hi hs ht p

omit [SigmaCompactSpace M] in
theorem geometric_positive_of_cube_or_empty (W : Opens M)
    (hW : W=⊥ ∨ HasDiffeomorphicCubeChart c hc A W) (p : ℕ) :
    Subsingleton (NonnegativeCohomology.Cohomology
      (NativeGeometricCurrents.d A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n W)
      (NativeGeometricCurrents.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n W) (p+1)) := by
  rcases hW with rfl | ⟨j,hj,e,he,hi,hs,ht⟩
  · let := geometricSpace_bot c hc A (p+1)
    infer_instance
  · by_cases hp : p+1≤n
    · generalize hq : n-(p+1)=q
      let := NativeOpenFlat.diffeomorphicCube_off_top c hc A W j hj e he hi hs ht q (by omega)
      exact (nonnegativeCurrentEquiv c hc A W (p+1) q (by omega)).injective.subsingleton
    · let := NativeGeometricCurrents.space_above A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n W (p+1) (by omega)
      infer_instance

theorem integration_zero_of_cube_or_empty (W : Opens M)
    (hW : W=⊥ ∨ HasDiffeomorphicCubeChart c hc A W) :
    Bijective (integrationNonnegativeCohomology c hc A O K W 0) := by
  apply (integrationNonnegative_bijective_iff c hc A O K W 0 n (by omega)).mpr
  rcases hW with rfl | hW
  · exact comparisonOn_bot c hc A O K 0 n (by omega)
  · exact comparisonOn_diffeomorphic_cube c hc A O K W hW 0 n (by omega)

end ANNS.NativeFixedIntegration
