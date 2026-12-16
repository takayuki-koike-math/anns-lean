module

public import ANNS.ChapterII.FrameGaugeCurrents
public import ANNS.ChapterII.LocalDRTransposeSquare
public import ANNS.ChapterII.LocalDRScalarRestriction

/-! # ANNS II.3.65, II.3.73. Restriction of currents in a flat gauge, on complexes and cohomology. -/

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

theorem forget_square (n : ℕ) :
    (fullIso c hc A g D n).hom ≫
      DualComplex.forgetMap A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n K =
    ScalarRestriction.map D K n ≫ (lfIso c hc A g D K n).hom :=
  Transpose.iso_square
    (FlatBundleCurrents.testDifferential A (c.nativeConnection hc A) K)
    (ManifoldCurrents.testDifferential D K)
    (FlatBundleCurrents.testDifferential_square A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K)
    (ManifoldCurrents.testDifferential_square D K)
    (fun p ↦ smoothDCLM (p := p) A (c.nativeConnection hc A))
    (fun p ↦ ManifoldExteriorDerivative.smoothDCLM (p := p) D)
    (smoothDCLM_square_parallel A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A))
    (ManifoldDeRham.consecutive_d_zero D)
    (test c hc A g D K) (test_d c hc A g D K)
    (smooth c hc A g D) (fun p η ↦ (formsEquiv_d c hc A g D p η).symm)
    (DualComplex.testIncl A K) (DualComplex.testIncl_d A (c.nativeConnection hc A) K)
    (ScalarRestriction.testIncl D K) (ScalarRestriction.testIncl_d D K) (fun _ _ ↦ rfl) n

theorem forget_class (n : ℕ) (q : ℤ) (x : ManifoldCompactCurrent.IntegerCohomology D n q) :
    (HomologicalComplex.homologyMap
      (DualComplex.forgetMap A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n K) q).hom
        (full c hc A g D n q x) =
      lf c hc A g D K n q (ScalarRestriction.forget D K n q x) :=
  Transpose.square_homology (fullIso c hc A g D n) (lfIso c hc A g D K n) _ _
    (forget_square c hc A g D K n) q x

end Tests

end ANNS.ChapterII.LocalDeRham.Gauge
