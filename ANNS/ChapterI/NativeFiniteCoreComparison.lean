module

public import ANNS.ChapterI.NativeFiniteEnd
public import ANNS.ChapterI.NativeSupportedComparison

/-! # I.8.49 and I.8.53 for compact manifolds and manifolds with product ends

The two integration isomorphisms use the actual signed integer current
complexes. All four dimensions are finite and agree. -/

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

local instance coreCompareModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance coreCompareModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance coreCompareModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance coreCompareFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance coreCompareOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance coreCompareOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance coreCompareOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance coreComparePrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance coreComparePrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance coreCompareGlobalGroup : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance coreCompareGlobalModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance coreCompareGlobalTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance coreCompareGlobalSMul : ∀ p,ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance coreCompareGlobalConstSMul : ∀ p,ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance



local instance coreCompareFormsGroup : ∀ p,AddCommGroup (Primal.Forms A p) := fun _ ↦ inferInstance
local instance coreCompareFormsModule : ∀ p,Module ℂ (Primal.Forms A p) := fun _ ↦ inferInstance


variable (p q : ℕ) (h : p+q=n)

abbrev OrdinaryCurrent (p : ℕ) :=
  FlatBundleCurrents.GeometricCohomology A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K n (p : ℤ)

def ordinaryGeometricIntegrationEquiv :
    c.primalFrechetDeRham hc A p ≃ₗ[ℂ] OrdinaryCurrent c hc A K p :=
  ((c.primalFrechetAlgebraicEquiv hc A p).trans (generalIntegrationEquiv c hc A O K p q h)).trans
    (ContinuousDualComplex.integerUnsignedEquivAt _ _ n q p (by omega)).symm

theorem ordinaryGeometricIntegrationEquiv_apply (x : c.primalFrechetDeRham hc A p) :
    ordinaryGeometricIntegrationEquiv c hc A O K p q h x=
      globalGeometricCohomologyMap c hc A O K p q h (c.primalFrechetAlgebraicEquiv hc A p x) := rfl

variable (H : HasFiniteCore c hc A)

def poincareOfCore :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := frechet_finite_of_core c hc A H p
  exact dualFirstPoincareContinuousEquiv c hc A O K p q h

def supportedIntegrationOfCore :
    c.nativeCompactSupportDeRham hc A q ≃ₗ[ℂ] DualSupportedCurrent c hc A q := by
  let := frechet_finite_of_core c hc A H p
  let := frechet_finite_of_core c hc A H (p+1)
  exact supportedIntegrationEquiv c hc A O K p q h

theorem poincareOfCore_integral (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    poincareOfCore c hc A O K p q h H (c.primalFrechetClassOf hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
      (-1 : ℂ)^(p*q) * NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) :=
  dualFirstPoincareEquiv_integral c hc A O K p q h α η

include O H h in
theorem four_groups_of_core :
    FiniteDimensional ℂ (c.primalFrechetDeRham hc A p) ∧
    FiniteDimensional ℂ (OrdinaryCurrent c hc A K p) ∧
    FiniteDimensional ℂ (c.nativeCompactSupportDeRham hc A q) ∧
    FiniteDimensional ℂ (DualSupportedCurrent c hc A q) ∧
    Module.finrank ℂ (c.primalFrechetDeRham hc A p)=Module.finrank ℂ (OrdinaryCurrent c hc A K p) ∧
    Module.finrank ℂ (c.primalFrechetDeRham hc A p)=Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q) ∧
    Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q)=Module.finrank ℂ (DualSupportedCurrent c hc A q) := by
  let hp := frechet_finite_of_core c hc A H p
  let hq := AlgebraicPairing.finite_right (frechetPoincareEquiv c hc A O K p q h)
  let f := ordinaryGeometricIntegrationEquiv c hc A O K p q h
  let g := supportedIntegrationOfCore c hc A O K p q h H
  exact ⟨hp,f.finiteDimensional,hq,g.finiteDimensional,f.finrank_eq,
    compactSupport_finrank c hc A O K p q h,g.finrank_eq⟩

variable [CompactSpace M]

def poincareCompact :
    c.primalFrechetDeRham hc A p ≃L[ℂ] StrongDual ℂ (c.nativeCompactSupportDeRham hc A q) :=
  poincareOfCore c hc A O K p q h (core_compact c hc A)

def supportedIntegrationCompact :
    c.nativeCompactSupportDeRham hc A q ≃ₗ[ℂ] DualSupportedCurrent c hc A q :=
  supportedIntegrationOfCore c hc A O K p q h (core_compact c hc A)

end ANNS.NativeFixedIntegration
