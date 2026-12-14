module

public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeOpenChartIntegral

/-! # Degree-zero intrinsic integration is injective on general flat manifolds

In top test degree the actual current boundary vanishes because alternating
forms above the manifold dimension vanish. Thus the proved form-to-current
injection descends to the actual degree-zero cohomology quotient, on every
open and globally. No good cover or global trivialization is required.
-/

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

local instance degreeZeroModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance degreeZeroModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance degreeZeroModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance degreeZeroFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance zeroInjectivityOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance zeroInjectivityOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance zeroInjectivityOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance zeroInjectivityPrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance zeroInjectivityPrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance zeroInjectivityGlobalGroup : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance zeroInjectivityGlobalModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance zeroInjectivityGlobalTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance zeroInjectivityGlobalSMul : ∀ p,ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance zeroInjectivityGlobalConstSMul : ∀ p,ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance



theorem cohomologyMap_zero_injective :
    Injective (cohomologyMap c hc A O K U 0 n (by omega)) := by
  have hzero : ∀ z : NativeOpenFlat.Cohomology c hc A U 0,
      cohomologyMap c hc A O K U 0 n (by omega) z=0 → z=0 := by
    intro z
    refine Quotient.inductionOn z ?_
    intro α hα
    change cohomologyMap c hc A O K U 0 n (by omega)
      (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) 0 α)=0 at hα
    rw [cohomologyMap_classOf] at hα
    obtain ⟨S,hS⟩ := (ContinuousDualComplex.classOf_zero_iff
      (openTestD A (c.nativeConnection hc A) U)
      (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U)
      n (integrationCycles c hc A O K U 0 n (by omega) α)).mp hα
    let : Subsingleton (OpenTests A U (n+1)) :=
      NativeOpenCurrents.openTests_subsingleton A U (n+1) (by simp)
    have hval : integration c hc A O K U 0 n (by omega) α.val=0 := by
      change (integrationCycles c hc A O K U 0 n (by omega) α).val=0
      rw [← hS]
      apply ContinuousLinearMap.ext
      intro η
      change S (openTestD A (c.nativeConnection hc A) U n η)=0
      rw [Subsingleton.elim (openTestD A (c.nativeConnection hc A) U n η) 0,map_zero]
    have ha : α.val=0 := by
      apply NativeRegularCurrent.openCurrent_injective A (orderedBasis n 0 n (by omega)) volume O K U
      change integration c hc A O K U 0 n (by omega) α.val=
        integration c hc A O K U 0 n (by omega) 0
      rw [map_zero]
      exact hval
    have ha' : α=0 := Subtype.ext ha
    change NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) 0 α=0
    rw [ha',map_zero]
  intro x y hxy
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub,hxy,sub_self]

theorem geometricCohomologyMap_zero_injective :
    Injective (geometricCohomologyMap c hc A O K U 0 n (by omega)) := by
  exact (NativeOpenCurrents.geometricUnsignedEquivAt A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U n n 0 (by omega)).symm.injective.comp
      (cohomologyMap_zero_injective c hc A O K U)

omit U in
theorem globalCohomologyMap_zero_injective :
    Injective (globalCohomologyMap c hc A O K 0 n (by omega)) := by
  exact (NativeOpenCurrents.topCohomologyEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K n).injective.comp
      ((cohomologyMap_zero_injective c hc A O K ⊤).comp
        (NativeOpenFlat.topCohomologyEquiv c hc A 0).symm.injective)

omit U in
theorem globalGeometricCohomologyMap_zero_injective :
    Injective (globalGeometricCohomologyMap c hc A O K 0 n (by omega)) := by
  exact (ContinuousDualComplex.integerUnsignedEquivAt _ _ n n 0 (by omega)).symm.injective.comp
    (globalCohomologyMap_zero_injective c hc A O K)

end ANNS.NativeFixedIntegration
