module

public import ANNS.ChapterII.LocalDRIntegration

/-! # ANNS II.3.65, II.3.73. The current side of (85) in the original integer indexing of Chapter I. -/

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

local instance : ∀ p, AddCommGroup (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, Module ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, TopologicalSpace (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance : ∀ p, ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance


abbrev Geometric (q : ℕ) :=
  FlatBundleCurrents.GeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n q

def topCurrents (q p : ℕ) (h : q+p=n) :
    (currents c hc A).Cohomology q ≃ₗ[ℂ] Geometric c hc A K q :=
  (nonnegativeCurrentEquiv c hc A ⊤ q p h).trans
    ((NativeOpenCurrents.topCohomologyEquiv A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K p).trans
      (ContinuousDualComplex.integerUnsignedEquivAt _ _ n p q (by omega)).symm)

theorem topCurrents_map (q p : ℕ) (h : q+p=n) (x : NativeOpenFlat.Cohomology c hc A ⊤ q) :
    topCurrents c hc A K q p h (integrationNonnegativeCohomology c hc A O K ⊤ q x) =
      globalGeometricCohomologyMap c hc A O K q p h
        (NativeOpenFlat.topCohomologyEquiv c hc A q x) := by
  have he := (congrArg (NativeOpenCurrents.topCohomologyEquiv A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K p)
      (nonnegativeCurrentEquiv_map c hc A O K ⊤ q p h x)).trans
    (globalCohomologyMap_open c hc A O K q p h x).symm
  exact congrArg (ContinuousDualComplex.integerUnsignedEquivAt
    (FlatBundleCurrents.testDifferential A (c.nativeConnection hc A) K)
    (FlatBundleCurrents.testDifferential_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K) n p q (by omega)).symm he

def currentComparison (q : ℕ) :
    (currents c hc A).Cohomology q ≃ₗ[ℂ] Geometric c hc A K q := by
  by_cases h : q ≤ n
  · exact topCurrents c hc A K q (n-q) (by omega)
  · let : Subsingleton (Geometric c hc A K q) :=
      FlatBundleCurrents.geometric_above A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n q (by omega)
    let : Subsingleton (((currents c hc A).P q).obj ⊤) :=
      NativeGeometricCurrents.space_above A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n ⊤ q (by omega)
    exact LinearEquiv.ofSubsingleton _ _

def example_3_65_currents (q : ℕ) :
    (H M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] Geometric c hc A K q :=
  (ordinaryCurrent c hc A O K q).trans (currentComparison c hc A K q)

end ANNS.ChapterII.LocalDeRham
