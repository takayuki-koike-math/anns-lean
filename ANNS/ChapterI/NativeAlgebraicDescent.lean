module

public import ANNS.ChapterI.NativeAlgebraicPairing

/-! # Descent of Poincaré duality for arbitrary open covers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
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

local instance algDescModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance algDescModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance algDescModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance algDescFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance algDescOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance algDescOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance algDescOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance algDescPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance algDescPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

open NativeCechForms

def DualityOn (W : Opens M) : Prop :=
  ∀ p q (h : p+q=n), Bijective (openPoincarePairing c hc A O K W p q h)

theorem algebraicCohomologyMap_of_duality (U : Opens M) (hU : DualityOn c hc A O K U) (p : ℕ) :
    Bijective (algebraicCohomologyMap c hc A O K U p) := by
  by_cases hp : p≤n
  · exact (algebraicCohomologyMap_bijective_iff c hc A O K U p (n-p) (by omega)).mpr (hU p (n-p) (by omega))
  · let := primalSpace_above c hc A U p (by omega)
    let := ReverseTestDual.space_above n (OpenTests A U)
      (NativeOpenCurrents.openTests_subsingleton A U (n+1) (by simp)) p (by omega)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩

theorem dualityOn_of_intersections {κ : Type*} (U : κ → Opens M)
    (h : ∀ p (t : Fin (p+1) → κ),DualityOn c hc A O K (intersection U t)) :
    DualityOn c hc A O K (ambient U) := by
  intro p q hpq
  apply (algebraicCohomologyMap_bijective_iff c hc A O K (ambient U) p q hpq).mp
  exact LinearOpenComplex.localMap_bijective_of_intersections
    (NativePrimalPresheaf.presheaf A) (algebraicTestSheaf c hc A)
    (NativePrimalPresheaf.presheafD A (c.nativePrimalConnection hc A))
    (algebraicTestD c hc A)
    (fun j W α ↦ NativeOpenFlat.d_square c hc A W j α)
    (fun j W T ↦ ReverseTestDual.d_square n _ (NativeOpenCompact.d_square A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W) j T)
    (algebraicIntegrationPresheaf c hc A O K) (fun j W α ↦ algebraicIntegration_d c hc A O K W j α) U
    (NativePrimalPresheaf.presheaf_augmentationExact A U)
    (fun j ↦ AlgebraicTestCech.augmentation_exact (A.formCover (Fin (ReverseTestDual.index n j)))
      U (ManifoldCoverPartition.partition (E := Fin n → ℝ) U))
    (NativePrimalPresheaf.presheaf_rows A U)
    (fun j ↦ AlgebraicTestCech.rows_exact (A.formCover (Fin (ReverseTestDual.index n j)))
      U (ManifoldCoverPartition.partition (E := Fin n → ℝ) U))
    (fun j t k ↦ algebraicCohomologyMap_of_duality c hc A O K (intersection U t) (h j t) k) p

theorem dualityOn_bot : DualityOn c hc A O K ⊥ := by
  have H := dualityOn_of_intersections c hc A O K (fun _ : Empty ↦ (⊥ : Opens M))
    (fun _ t ↦ Empty.elim (t 0))
  simpa [ambient] using H

end ANNS.NativeFixedIntegration
