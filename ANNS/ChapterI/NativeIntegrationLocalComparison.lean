module

public import ANNS.ChapterI.NativeGeometricIntegrationQuotient
public import ANNS.ChapterI.NativeIntegrationFiniteCover
public import ANNS.ChapterI.LinearOpenComplexLocalComparison
public import ANNS.ChapterI.NativePrimalBounds

/-! # Intrinsic integration globalizes from arbitrary local comparisons

Intersections may have nonzero cohomology. The actual integration map is
used throughout, with its proved restriction and differential identities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal NativeCechForms

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance nativeLocalCompareModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance nativeLocalCompareModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance nativeLocalCompareModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance nativeLocalCompareFiber (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance
local instance nativeLocalComparePrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance nativeLocalComparePrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance nativeLocalCompareGeometricGroup (U : Opens M) : ∀ p,AddCommGroup (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance
local instance nativeLocalCompareGeometricModule (U : Opens M) : ∀ p,Module ℂ (NativeGeometricCurrents.Space A
    (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n U p) := fun _ ↦ inferInstance

omit [T2Space M] [SigmaCompactSpace M] in
theorem primalSpace_above (U : Opens M) (p : ℕ) (hp : n<p) : Subsingleton (Primal.Open.Space A U p) := by
  constructor
  intro α β
  apply Primal.Open.ext A
  intro x _
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  apply Primal.coordinate_injective_at A α.val β.val j hj
  exact (FormDegreeBounds.alternating_eq_zero p (by simpa using hp) _).trans
    (FormDegreeBounds.alternating_eq_zero p (by simpa using hp) _).symm

theorem integrationNonnegative_above (U : Opens M) (p : ℕ) (hp : n<p) :
    Bijective (integrationNonnegativeCohomology c hc A O K U p) := by
  let := primalSpace_above c hc A U p hp
  let := NativeGeometricCurrents.space_above A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n U p hp
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

theorem integrationNonnegative_of_comparisonOn (U : Opens M) (hU : ComparisonOn c hc A O K U) (p : ℕ) :
    Bijective (integrationNonnegativeCohomology c hc A O K U p) := by
  by_cases hp : p≤n
  · exact (integrationNonnegative_bijective_iff c hc A O K U p (n-p) (by omega)).mpr (hU p (n-p) (by omega))
  · exact integrationNonnegative_above c hc A O K U p (by omega)

theorem comparisonOn_of_intersection_comparisons {κ : Type*} (U : κ → Opens M)
    (h : ∀ p (t : Fin (p+1) → κ),ComparisonOn c hc A O K (intersection U t)) :
    ComparisonOn c hc A O K (ambient U) := by
  intro p q hpq
  apply (integrationNonnegative_bijective_iff c hc A O K (ambient U) p q hpq).mp
  exact LinearOpenComplex.localMap_bijective_of_intersections
    (NativePrimalPresheaf.presheaf A)
    (NativeGeometricCurrents.presheaf A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
    (NativeGeometricCurrents.presheafD A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n)
    (fun j W α ↦ NativeOpenFlat.d_square c hc A W j α)
    (fun j W T ↦ NativeGeometricCurrents.d_square A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n W j T)
    (integrationPresheaf c hc A O K) (fun j W α ↦ geometricIntegration_d c hc A O K W j α) U
    (NativePrimalPresheaf.presheaf_augmentationExact A U)
    (NativeGeometricCurrents.presheaf_augmentationExact A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (ManifoldCoverPartition.partition (E := Fin n → ℝ) U))
    (NativePrimalPresheaf.presheaf_rows A U)
    (NativeGeometricCurrents.presheaf_rows A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U (ManifoldCoverPartition.partition (E := Fin n → ℝ) U))
    (fun j t k ↦ integrationNonnegative_of_comparisonOn c hc A O K (intersection U t) (h j t) k) p

end ANNS.NativeFixedIntegration
