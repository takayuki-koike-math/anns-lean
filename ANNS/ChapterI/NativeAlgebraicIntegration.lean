module

public import ANNS.ChapterI.NativeGeneralPoincarePairing
public import ANNS.ChapterI.NativeIntegrationLocalComparison
public import ANNS.ChapterI.AlgebraicTestDualAugmentation
public import ANNS.ChapterI.ReverseTestDualMaps
public import ANNS.ChapterI.ReverseTestDualEvaluation

/-! # Integration into algebraic duals of compactly supported forms -/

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

local instance nativeAlgModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance nativeAlgModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance nativeAlgModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance nativeAlgFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance nativeAlgOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance nativeAlgOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance nativeAlgOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance nativeAlgPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance nativeAlgPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

def algebraicTestSheaf (p : ℕ) : LinearOpenPresheaf M :=
  AlgebraicTestCech.presheaf (A.formCover (Fin (ReverseTestDual.index n p)))

def algebraicTestD (p : ℕ) : LinearOpenPresheaf.Hom (algebraicTestSheaf c hc A p)
    (algebraicTestSheaf c hc A (p+1)) where
  component U := ReverseTestDual.d n (NativeOpenCompact.d A (c.nativeConnection hc A) U) p
  natural U V h T := ReverseTestDual.pull_d (C := OpenTests A U) (D := OpenTests A V) n
    (fun q ↦ ((A.formCover (Fin q)).openInclusion U V h).toLinearMap)
    (NativeOpenCompact.d A (c.nativeConnection hc A) U)
    (NativeOpenCompact.d A (c.nativeConnection hc A) V)
    (fun q η ↦ openTestD_inclusion A (c.nativeConnection hc A) U V h q η) p T

def integrationForget (U : Opens M) (p q : ℕ) (h : p+q=n) :
    Primal.Open.Space A U p →ₗ[ℂ] Module.Dual ℂ (OpenTests A U q) where
  toFun α := (integration c hc A O K U p q h α).toLinearMap
  map_add' α β := by rw [map_add]; rfl
  map_smul' a α := by rw [map_smul]; rfl

def algebraicIntegration (U : Opens M) (p : ℕ) :
    Primal.Open.Space A U p →ₗ[ℂ] ReverseTestDual.Space n (OpenTests A U) p :=
  if hp : p≤n then
    (ReverseTestDual.atDegree n (OpenTests A U) p (n-p) (by omega)).symm.toLinearMap.comp
      (integrationForget c hc A O K U p (n-p) (by omega))
  else 0

theorem algebraicIntegration_atDegree (U : Opens M) (p q : ℕ) (h : p+q=n)
    (α : Primal.Open.Space A U p) :
    ReverseTestDual.atDegree n (OpenTests A U) p q h (algebraicIntegration c hc A O K U p α)=
      (integration c hc A O K U p q h α).toLinearMap := by
  have hq : q=n-p := by omega
  subst q
  rw [algebraicIntegration, dite_eq_left (show p≤n by omega)]
  exact LinearEquiv.apply_symm_apply _ _

theorem algebraicIntegration_d (U : Opens M) (p : ℕ) (α : Primal.Open.Space A U p) :
    algebraicIntegration c hc A O K U (p+1) (NativeOpenFlat.d c hc A U p α)=
      ReverseTestDual.d n (NativeOpenCompact.d A (c.nativeConnection hc A) U) p
        (algebraicIntegration c hc A O K U p α) := by
  by_cases hp : p<n
  · let q := n-(p+1)
    have h : p+q+1=n := by dsimp [q]; omega
    apply (ReverseTestDual.atDegree n (OpenTests A U) (p+1) q (by omega)).injective
    rw [algebraicIntegration_atDegree, ReverseTestDual.d_atDegree n _ p q h, algebraicIntegration_atDegree]
    exact congrArg (fun T : NativeOpenCurrents.Current A U q ↦ T.toLinearMap)
      (integration_d c hc A O K U p q h.symm α).symm
  · rw [ReverseTestDual.d_eq_zero n _ _ (by omega), algebraicIntegration,
      dite_eq_right (show ¬p+1≤n by omega), LinearMap.zero_apply, LinearMap.zero_apply]

theorem algebraicIntegration_restriction (U V : Opens M) (hUV : U ≤ V) (p : ℕ)
    (α : Primal.Open.Space A V p) :
    algebraicIntegration c hc A O K U p (Primal.Open.restriction A U V hUV α)=
      ReverseTestDual.pull (C := OpenTests A U) (D := OpenTests A V) n
        (fun q ↦ ((A.formCover (Fin q)).openInclusion U V hUV).toLinearMap)
        p (algebraicIntegration c hc A O K V p α) := by
  by_cases hp : p≤n
  · apply (ReverseTestDual.atDegree n (OpenTests A U) p (n-p) (by omega)).injective
    rw [ReverseTestDual.atDegree_pull, algebraicIntegration_atDegree, algebraicIntegration_atDegree,
      integration_restriction]
    rfl
  · rw [algebraicIntegration, algebraicIntegration, dite_eq_right hp, dite_eq_right hp,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

def algebraicIntegrationPresheaf (p : ℕ) : LinearOpenPresheaf.Hom (NativePrimalPresheaf.presheaf A p)
    (algebraicTestSheaf c hc A p) where
  component U := algebraicIntegration c hc A O K U p
  natural U V h α := algebraicIntegration_restriction c hc A O K U V h p α

end ANNS.NativeFixedIntegration
