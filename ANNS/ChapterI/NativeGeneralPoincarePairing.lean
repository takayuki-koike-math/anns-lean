module

public import ANNS.ChapterI.NativeCurrentEvaluation
public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeFixedDimensionIntegration
public import ANNS.ChapterI.NativeOpenFlatCohomology

/-! # The actual Poincare integral pairing on every open manifold domain

The ordinary primal quotient is paired with the original compact-support
dual-coefficient quotient. Evaluation on representatives is the intrinsic
integral. Restriction is adjoint to extension by zero, and the compact
exhaustion has no effect. Bijectivity on general noncompact manifolds is
not asserted in this construction.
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

local instance generalPoincareModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance generalPoincareModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance generalPoincareModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance generalPoincareFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance generalPoincareOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance generalPoincareOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance generalPoincareOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance generalPoincarePrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance generalPoincarePrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance generalPoincareCyclesGroup (q : ℕ) : AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance generalPoincareCyclesModule (q : ℕ) : Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module

def openPoincarePairing (p q : ℕ) (h : p+q=n) :
    NativeOpenFlat.Cohomology c hc A U p →ₗ[ℂ]
      Module.Dual ℂ (NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U q) :=
  (NativeOpenCurrents.evaluation A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U q).comp (cohomologyMap c hc A O K U p q h)

theorem openPoincarePairing_integral (p q : ℕ) (h : p+q=n)
    (α : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A U) p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) U) q) :
    openPoincarePairing c hc A O K U p q h
      (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) p α)
      (NonnegativeCohomology.classOf _
        (NativeOpenCompact.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) q η)=
      NativeRegularCurrent.openCurrentLM A (orderedBasis n p q h) volume O K U α.val η.val := rfl

theorem openPoincarePairing_restriction (V : Opens M) (hUV : U ≤ V)
    (p q : ℕ) (h : p+q=n) (x : NativeOpenFlat.Cohomology c hc A V p)
    (y : NativeOpenCompact.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) U q) :
    openPoincarePairing c hc A O K U p q h
      (NativeOpenFlat.cohomologyRestriction c hc A U V hUV p x) y=
    openPoincarePairing c hc A O K V p q h x
      (NativeOpenCurrents.testCohomologyInclusion A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) U V hUV q y) := by
  change NativeOpenCurrents.evaluation A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U q (cohomologyMap c hc A O K U p q h
      (NativeOpenFlat.cohomologyRestriction c hc A U V hUV p x)) y=_
  rw [cohomologyMap_restriction,NativeOpenCurrents.evaluation_restriction]
  rfl

theorem openPoincarePairing_change_exhaustion (L : CompactExhaustion M)
    (p q : ℕ) (h : p+q=n) (x : NativeOpenFlat.Cohomology c hc A U p) :
    openPoincarePairing c hc A O K U p q h x=openPoincarePairing c hc A O L U p q h x := by
  change NativeOpenCurrents.evaluation A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U q (cohomologyMap c hc A O K U p q h x)=_
  rw [cohomologyMap_change_exhaustion c hc A O K U L]
  rfl

end ANNS.NativeFixedIntegration
