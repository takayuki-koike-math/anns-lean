module

public import ANNS.ChapterI.NativeFixedDimensionIntegration
public import ANNS.ChapterI.NativeOpenFlatCohomology

/-! # I.8.53: intrinsic integration descends to actual cohomology

In every complementary degree, closed native forms define closed currents
and exact forms define actual current boundaries. This includes zero form
degree and zero test degree. The quotient map is therefore constructed from
the intrinsic integral, with an explicit representative formula, and is
placed in the existing signed integer-degree current complex.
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

local instance (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance

variable (U : Opens M)

local instance integrationOpenGroup : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationOpenModule : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationOpenTopology : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationPrimalGroup : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance integrationPrimalModule : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance (q : ℕ) : AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance (q : ℕ) : Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module

theorem integration_closed (p q : ℕ) (h : p+q=n) (α : Primal.Open.Space A U p)
    (hα : NativeOpenFlat.d c hc A U p α=0) :
    integration c hc A O K U p q h α ∈ ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q := by
  cases q with
  | zero => trivial
  | succ q =>
    change NativeOpenCurrents.d A (c.nativeConnection hc A) U q _=0
    rw [integration_unsigned_d c hc A O K U p q (by omega) α,hα,map_zero]
    apply ContinuousLinearMap.ext
    intro f
    exact mul_zero _

def integrationCycles (p q : ℕ) (h : p+q=n) :
    NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A U) p →ₗ[ℂ]
      ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q :=
  ((integration c hc A O K U p q h).comp
    (NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A U) p).subtype).codRestrict _
      (fun α ↦ integration_closed c hc A O K U p q h α.val α.property)

theorem integration_boundaries (p q : ℕ) (h : p+q=n) :
    NonnegativeCohomology.boundaries (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U) p ≤
      (ContinuousDualComplex.boundary (openTestD A (c.nativeConnection hc A) U)
        (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) q).range.comap
          (integrationCycles c hc A O K U p q h) := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨α,rfl⟩
    refine ⟨(-1 : ℂ)^(p+1) • integration c hc A O K U p (q+1) (by omega) α,?_⟩
    apply Subtype.ext
    change NativeOpenCurrents.d A (c.nativeConnection hc A) U q
      ((-1 : ℂ)^(p+1) • integration c hc A O K U p (q+1) (by omega) α)=
        integration c hc A O K U (p+1) q h (NativeOpenFlat.d c hc A U p α)
    rw [map_smul,integration_unsigned_d c hc A O K U p q (by omega) α,smul_smul,← mul_pow]
    norm_num

def cohomologyMap (p q : ℕ) (h : p+q=n) : NativeOpenFlat.Cohomology c hc A U p →ₗ[ℂ]
    NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q :=
  let P := NonnegativeCohomology.boundaries (NativeOpenFlat.d c hc A U) (NativeOpenFlat.d_square c hc A U) p
  let Q := (ContinuousDualComplex.boundary (openTestD A (c.nativeConnection hc A) U)
    (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) q).range
  let f := integrationCycles c hc A O K U p q h
  Submodule.mapQ (τ₁₂ := RingHom.id ℂ) P Q f (integration_boundaries c hc A O K U p q h)

theorem cohomologyMap_classOf (p q : ℕ) (h : p+q=n)
    (α : NonnegativeCohomology.cycles (NativeOpenFlat.d c hc A U) p) :
    cohomologyMap c hc A O K U p q h
      (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c hc A U) p α)=
        ContinuousDualComplex.classOf (openTestD A (c.nativeConnection hc A) U)
          (openTestD_comp A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U) q
            (integrationCycles c hc A O K U p q h α) := rfl

def geometricCohomologyMap (p q : ℕ) (h : p+q=n) : NativeOpenFlat.Cohomology c hc A U p →ₗ[ℂ]
    NativeOpenCurrents.GeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U n p :=
  (NativeOpenCurrents.geometricUnsignedEquivAt A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) U n q p (by omega)).symm.toLinearMap.comp
      (cohomologyMap c hc A O K U p q h)

end ANNS.NativeFixedIntegration
