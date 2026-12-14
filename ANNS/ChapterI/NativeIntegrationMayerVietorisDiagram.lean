module

public import ANNS.ChapterI.NativeIntegrationConnectingDiagram
public import ANNS.ChapterI.NativeIntegrationNaturality
public import ANNS.ChapterI.NativeFlatQuotientNaturality
public import ANNS.ChapterI.NativeSignedQuotientNaturality
public import ANNS.ChapterI.NativeSignedHomologyRepresentatives
public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients

/-! # I.8.53: the complete actual integration Mayer-Vietoris diagram

The intrinsic integration map commutes with the actual quotient restriction
and difference maps. Together with the previously proved connecting square,
these are all squares of the native ordinary/signed-current comparison.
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

local instance integrationMVDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationMVDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationMVDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationMVDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance integrationMVDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationMVDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationMVDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationMVDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance integrationMVDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance integrationMVDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance integrationMVDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance integrationMVDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance integrationMVDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module


local instance integrationMVFlatGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.addCommGroup _
local instance integrationMVFlatModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenFlat.Cohomology c hc A W p) := Submodule.Quotient.module _
local instance integrationMVCurrentGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.addCommGroup _
local instance integrationMVCurrentModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) W p) := Submodule.Quotient.module _

variable (U V : Opens M)

def pairCohomologyMap (p q : ℕ) (h : p+q=n) :
    (NativeOpenFlat.Cohomology c hc A U p × NativeOpenFlat.Cohomology c hc A V p) →ₗ[ℂ]
      (NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) U q ×
       NativeOpenCurrents.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) V q) :=
  (cohomologyMap c hc A O K U p q h).prodMap (cohomologyMap c hc A O K V p q h)

theorem cohomologyMap_diagonal (p q : ℕ) (h : p+q=n) :
    (pairCohomologyMap c hc A O K U V p q h).comp (NativeOpenFlat.diagonalOnQuotients c hc A U V p)=
      (NativeOpenSignedCurrents.restrictionOnQuotients A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V q).comp (cohomologyMap c hc A O K (U ⊔ V) p q h) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  change ((cohomologyMap c hc A O K U p q h) (NativeOpenFlat.diagonalOnQuotients c hc A U V p x).1,
    (cohomologyMap c hc A O K V p q h) (NativeOpenFlat.diagonalOnQuotients c hc A U V p x).2)=_
  rw [NativeOpenFlat.diagonalOnQuotients_apply,NativeOpenSignedCurrents.restrictionOnQuotients_apply]
  exact Prod.ext
    (cohomologyMap_restriction c hc A O K U (U ⊔ V) le_sup_left p q h x)
    (cohomologyMap_restriction c hc A O K V (U ⊔ V) le_sup_right p q h x)

theorem cohomologyMap_difference (p q : ℕ) (h : p+q=n) :
    (cohomologyMap c hc A O K (U ⊓ V) p q h).comp (NativeOpenFlat.differenceOnQuotients c hc A U V p)=
      (NativeOpenSignedCurrents.differenceOnQuotients A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U V q).comp (pairCohomologyMap c hc A O K U V p q h) := by
  apply LinearMap.ext
  intro x
  change cohomologyMap c hc A O K (U ⊓ V) p q h (NativeOpenFlat.differenceOnQuotients c hc A U V p x)=
    NativeOpenSignedCurrents.differenceOnQuotients A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U V q
        (cohomologyMap c hc A O K U p q h x.1,cohomologyMap c hc A O K V p q h x.2)
  rw [NativeOpenFlat.differenceOnQuotients_apply,NativeOpenSignedCurrents.differenceOnQuotients_apply,map_sub]
  exact congrArg₂ (fun a b ↦ a-b)
    (cohomologyMap_restriction c hc A O K (U ⊓ V) U inf_le_left p q h x.1)
    (cohomologyMap_restriction c hc A O K (U ⊓ V) V inf_le_right p q h x.2)

end ANNS.NativeFixedIntegration
