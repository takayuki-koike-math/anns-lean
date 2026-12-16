module

public import ANNS.ChapterII.FrameGaugeTests
public import ANNS.ChapterII.LocalDRScalarCurrentIso

/-! # ANNS II.3.65, II.3.73. The transposes in an arbitrary global flat trivialization. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc)) (g : c.LocalFlatGauge ⊤)

open NativeIdentityCanonical NativeIdentityFlat Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

namespace Tests
open BundleConnection
variable (K : CompactExhaustion M)


local instance : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,ContinuousConstSMul ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance : ∀ p,AddCommGroup (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance : ∀ p,Module ℂ (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance : ∀ p,TopologicalSpace (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance
local instance : ∀ p,ContinuousConstSMul ℂ (ManifoldDeRham.Space D p) := fun _ ↦ inferInstance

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

local instance : ∀ p, AddCommGroup (ManifoldCompactDeRham.Space D K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, Module ℂ (ManifoldCompactDeRham.Space D K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, TopologicalSpace (ManifoldCompactDeRham.Space D K p) :=
  fun _ ↦ inferInstance
local instance : ∀ p, ContinuousSMul ℂ (ManifoldCompactDeRham.Space D K p) :=
  fun p ↦ (D.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance : ∀ p, ContinuousConstSMul ℂ (ManifoldCompactDeRham.Space D K p) :=
  fun _ ↦ inferInstance


theorem test_d (p : ℕ) (η : FlatBundleCurrents.Tests A K p) :
    ManifoldCurrents.testDifferential D K p (test c hc A g D K p η) =
      test c hc A g D K (p+1) (FlatBundleCurrents.testDifferential A (c.nativeConnection hc A) K p η) :=
  Subtype.ext (formsEquiv_d c hc A g D p η.val).symm

def lfIso (n : ℕ) : ManifoldCurrents.geometricComplex D K n ≅
    FlatBundleCurrents.geometricComplex A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n :=
  Transpose.iso (FlatBundleCurrents.testDifferential A (c.nativeConnection hc A) K)
    (ManifoldCurrents.testDifferential D K)
    (FlatBundleCurrents.testDifferential_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K)
    (ManifoldCurrents.testDifferential_square D K)
    (test c hc A g D K) (test_d c hc A g D K) n

def fullIso (n : ℕ) : ManifoldCompactCurrent.integerComplex D n ≅
    FlatBundleCurrents.compactGeometricComplex A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n :=
  Transpose.iso (fun p ↦ smoothDCLM (p := p) A (c.nativeConnection hc A))
    (fun p ↦ ManifoldExteriorDerivative.smoothDCLM (p := p) D)
    (smoothDCLM_square_parallel A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)) (ManifoldDeRham.consecutive_d_zero D)
    (smooth c hc A g D) (fun p η ↦ (formsEquiv_d c hc A g D p η).symm) n

def lf (n : ℕ) (q : ℤ) : ManifoldCurrents.GeometricCohomology D K n q ≃ₗ[ℂ]
    FlatBundleCurrents.GeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) K n q :=
  (HomologicalComplex.homologyMapIso (lfIso c hc A g D K n) q).toLinearEquiv

def full (n : ℕ) (q : ℤ) : ManifoldCompactCurrent.IntegerCohomology D n q ≃ₗ[ℂ]
    FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n q :=
  (HomologicalComplex.homologyMapIso (fullIso c hc A g D n) q).toLinearEquiv


end Tests

end ANNS.ChapterII.LocalDeRham.Gauge
