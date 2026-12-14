module

public import ANNS.ChapterI.NativeFiniteCoverDimension
public import ANNS.ChapterI.BundleCompactCurrentEquiv
public import ANNS.ChapterI.FiniteCoverInduction
public import ANNS.ChapterI.NativeOpenCubeIntegration
public import ANNS.ChapterI.NativeIntegrationGlobalRepresentatives
public import ANNS.ChapterI.NativeCurrentMayerVietorisEndpoint
public import Mathlib.Algebra.FiveLemma
public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeFlatQuotientNaturality
public import ANNS.ChapterI.NativeSignedQuotientNaturality
public import ANNS.ChapterI.NativeSignedHomologyRepresentatives
public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients

/-! # I.8.53: compact-base intrinsic integration into compact currents

The actual LF-current comparison is transported through the proved
compact-base continuous identity, so its inverse does not introduce a new
comparison premise. The representative acts by the same intrinsic integral
on every smooth dual form. Finite adapted cube covers give bijectivity and
finite dimensionality, with the geometric sign convention retained.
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

local instance compactBaseIntegrationDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance compactBaseIntegrationDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance compactBaseIntegrationDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance compactBaseIntegrationDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance compactBaseIntegrationDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance compactBaseIntegrationDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance compactBaseIntegrationDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance compactBaseIntegrationDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance compactBaseIntegrationDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance compactBaseIntegrationDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance compactBaseIntegrationDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance compactBaseIntegrationDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance compactBaseIntegrationDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module


local instance compactBaseIntegrationFlatGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.addCommGroup _
local instance compactBaseIntegrationFlatModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.module _
local instance compactBaseIntegrationCurrentGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.addCommGroup _
local instance compactBaseIntegrationCurrentModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.module _




variable [CompactSpace M]

local instance compactIntegrationSmoothAdd : ∀ p,AddCommGroup (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance compactIntegrationSmoothModule : ∀ p,Module ℂ (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance compactIntegrationSmoothTopology : ∀ p,TopologicalSpace (BundleConnection.Forms A p) := fun _ ↦ inferInstance
local instance compactIntegrationGlobalAdd : ∀ p,AddCommGroup (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance compactIntegrationGlobalModule : ∀ p,Module ℂ (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance
local instance compactIntegrationGlobalTopology : ∀ p,TopologicalSpace (FlatBundleCurrents.Tests A K p) := fun _ ↦ inferInstance

def compactIntegrationCycles (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.cycles c hc A p →ₗ[ℂ]
    ContinuousDualComplex.cycles (fun k ↦ smoothDCLM (p := k) A (c.nativeConnection hc A)) q :=
  (ContinuousDualComplex.transposeCycles
    (fun k ↦ smoothDCLM (p := k) A (c.nativeConnection hc A))
    (FlatBundleCurrents.testDifferential A (c.nativeConnection hc A) K)
    (fun k ↦ (FlatBundleCurrents.compactBaseTestEquiv A K k).symm.toContinuousLinearMap)
    (FlatBundleCurrents.compactBaseTestEquiv_symm_d A (c.nativeConnection hc A) K) q).comp
      (globalIntegrationCycles c hc A O K p q h)

theorem compactIntegrationCycles_apply (p q : ℕ) (h : p+q=n)
    (a : FlatPrimalDeRham.cycles c hc A p) (f : BundleConnection.Forms A q) :
    (compactIntegrationCycles c hc A O K p q h a).val f=
      NativeRegularCurrent.regularLM A (orderedBasis n p q h) volume O K a.val
        ((FlatBundleCurrents.compactBaseTestEquiv A K q).symm f) := by
  change (globalIntegrationCycles c hc A O K p q h a).val
    ((FlatBundleCurrents.compactBaseTestEquiv A K q).symm f)=_
  rw [globalIntegrationCycles_val]

def compactCohomologyMap (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p →ₗ[ℂ]
    ContinuousDualComplex.Cohomology (fun k ↦ smoothDCLM (p := k) A (c.nativeConnection hc A))
      (smoothDCLM_square_parallel A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)) q :=
  (FlatBundleCurrents.compactBaseCohomologyEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K q).symm.toLinearMap.comp (globalCohomologyMap c hc A O K p q h)

theorem compactCohomologyMap_classOf (p q : ℕ) (h : p+q=n) (a : FlatPrimalDeRham.cycles c hc A p) :
    compactCohomologyMap c hc A O K p q h (FlatPrimalDeRham.classOf c hc A p a)=
      ContinuousDualComplex.classOf _
        (smoothDCLM_square_parallel A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A)) q
        (compactIntegrationCycles c hc A O K p q h a) := rfl

def compactGeometricCohomologyMap (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p →ₗ[ℂ]
    FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n p :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n q p (by omega)).symm.toLinearMap.comp
    (compactCohomologyMap c hc A O K p q h)

theorem compactCohomologyMap_bijective_of_global (p q : ℕ) (h : p+q=n)
    (hb : Function.Bijective (globalCohomologyMap c hc A O K p q h)) :
    Function.Bijective (compactCohomologyMap c hc A O K p q h) :=
  (FlatBundleCurrents.compactBaseCohomologyEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K q).symm.bijective.comp hb

def compactFiniteCubeIntegrationEquiv {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n p :=
  (globalFiniteCubeIntegrationEquiv c hc A O K s U hgood hcover p q h).trans
    ((FlatBundleCurrents.compactBaseCohomologyEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) K q).symm.trans
        (ContinuousDualComplex.integerUnsignedEquivAt _ _ n q p (by omega)).symm)

theorem compactFiniteCubeIntegrationEquiv_apply {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) (a : FlatPrimalDeRham.Cohomology c hc A p) :
    compactFiniteCubeIntegrationEquiv c hc A O K s U hgood hcover p q h a=
      compactGeometricCohomologyMap c hc A O K p q h a := rfl

include O K in
theorem compact_current_finite_cube_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (p q : ℕ) (h : p+q=n) :
    FiniteDimensional ℂ (FlatBundleCurrents.CompactGeometricCohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n p) := by
  let := global_finite_cube_cover c hc A s U hgood hcover p
  exact FiniteDimensional.of_surjective
    (compactFiniteCubeIntegrationEquiv c hc A O K s U hgood hcover p q h).toLinearMap
    (compactFiniteCubeIntegrationEquiv c hc A O K s U hgood hcover p q h).surjective

end ANNS.NativeFixedIntegration
