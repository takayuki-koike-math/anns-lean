module

public import ANNS.ChapterI.NativeSignedIntegrationConnecting
public import ANNS.ChapterI.NativeSignedHomologyRepresentatives
public import ANNS.ChapterI.NativeFlatMayerVietorisQuotients
public import ANNS.ChapterI.NativeSignedMayerVietorisQuotients

/-! # I.8.53: the actual uniform integration/connecting diagram

Intrinsic integration on native, possibly nontrivial flat coefficients is
transported to mathlib's actual homology. It commutes with the genuine
Mayer-Vietoris connecting morphisms in every adjacent complementary degree,
including the zero test-degree endpoint. Conjugating the same maps by the
proved quotient equivalences gives the diagram for the existing intrinsic
cohomology map. No commuting diagram or global quasi-isomorphism is assumed.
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

local instance integrationDiagramModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationDiagramModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationDiagramModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance integrationDiagramFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance


local instance integrationDiagramOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationDiagramOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationDiagramOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance integrationDiagramOpenSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance integrationDiagramOpenConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) :=
  fun _ ↦ inferInstance
local instance integrationDiagramPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance integrationDiagramPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

local instance integrationDiagramCyclesAdd (U : Opens M) (q : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).addCommGroup
local instance integrationDiagramCyclesModule (U : Opens M) (q : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q) :=
  (ContinuousDualComplex.cycles (openTestD A (c.nativeConnection hc A) U) q).module

def homologyIntegration (U : Opens M) (p q : ℕ) (h : p+q=n) :
    (NativeOpenFlat.complex c hc A U).homology p →ₗ[ℂ]
      (NativeOpenSignedCurrents.complex A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U).homology q :=
  (NativeOpenSignedCurrents.unsignedHomologyEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n U q).symm.toLinearMap.comp
      ((cohomologyMap c hc A O K U p q h).comp
        (NativeOpenFlat.homologyEquiv c hc A U p).toLinearMap)

theorem homologyIntegration_homologyClass (U : Opens M) (p q : ℕ) (h : p+q=n)
    (a : NativeOpenFlat.cycles c hc A U p) :
    homologyIntegration c hc A O K U p q h (NativeOpenFlat.homologyClass c hc A U p a)=
      NativeOpenSignedCurrents.homologyClass A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) n U q
          (signedClosedIntegration c hc A O K U p q h a) := by
  apply (NativeOpenSignedCurrents.unsignedHomologyEquiv A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n U q).injective
  simp only [homologyIntegration,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,NativeOpenFlat.homologyEquiv_homologyClass,
    cohomologyMap_classOf,NativeOpenSignedCurrents.unsignedHomologyEquiv_homologyClass]
  congr 1

variable (U V : Opens M)

theorem homologyIntegration_connecting (p q : ℕ) (h : n=p+q+1) :
    (homologyIntegration c hc A O K (U ⊔ V) (p+1) q (by omega)).comp
      (NativeOpenFlat.connecting c hc A U V p).hom=
        (NativeOpenSignedCurrents.connecting A (c.nativeConnection hc A)
          (c.nativeConnection_parallel hc A) n U V q).hom.comp
          (homologyIntegration c hc A O K (U ⊓ V) p (q+1) (by omega)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := NativeOpenFlat.homologyClass_surjective c hc A (U ⊓ V) p x
  obtain ⟨b,z,hb,hz,hF,hT⟩ := exists_compatible_signed_representatives c hc A O K U V p q h a
  change homologyIntegration c hc A O K (U ⊔ V) (p+1) q (by omega)
      ((NativeOpenFlat.connecting c hc A U V p).hom (NativeOpenFlat.homologyClass c hc A (U ⊓ V) p a))=
    (NativeOpenSignedCurrents.connecting A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n U V q).hom
      (homologyIntegration c hc A O K (U ⊓ V) p (q+1) (by omega)
        (NativeOpenFlat.homologyClass c hc A (U ⊓ V) p a))
  rw [hF,homologyIntegration_homologyClass,homologyIntegration_homologyClass]
  exact hT.symm

theorem cohomologyMap_connecting (p q : ℕ) (h : n=p+q+1) :
    (cohomologyMap c hc A O K (U ⊔ V) (p+1) q (by omega)).comp
      (NativeOpenFlat.connectingOnQuotients c hc A U V p)=
        (NativeOpenSignedCurrents.connectingOnQuotients A (c.nativeConnection hc A)
          (c.nativeConnection_parallel hc A) n U V q).comp
          (cohomologyMap c hc A O K (U ⊓ V) p (q+1) (by omega)) := by
  apply LinearMap.ext
  intro x
  have he := congrArg (fun f ↦ NativeOpenSignedCurrents.unsignedHomologyEquiv A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) n (U ⊔ V) q
      (f ((NativeOpenFlat.homologyEquiv c hc A (U ⊓ V) p).symm x)))
    (homologyIntegration_connecting c hc A O K U V p q h)
  simpa [homologyIntegration,NativeOpenFlat.connectingOnQuotients,
    NativeOpenSignedCurrents.connectingOnQuotients,CohomologyTransport.map] using he

end ANNS.NativeFixedIntegration
