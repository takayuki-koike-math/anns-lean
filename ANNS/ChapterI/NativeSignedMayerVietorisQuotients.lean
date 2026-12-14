module

public import ANNS.ChapterI.NativeFlatPairCohomology
public import ANNS.ChapterI.NativeSignedPairCohomology
public import ANNS.ChapterI.CompactMayerVietorisQuotients

/-! # Actual native Mayer-Vietoris sequences on concrete quotient spaces

The maps are transported from the proved native short exact sequences,
using actual product projections and representative-preserving homology
equivalences. Exactness is equality of the real ranges and kernels.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenSignedCurrents
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ) (n : ℕ)

local instance signedQuotientMVModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientMVModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientMVModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance signedQuotientMVFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance


local instance signedQuotientMVAdd (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientMVModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientMVTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance signedQuotientMVSMul (U : Opens M) : ∀ p,ContinuousSMul ℂ (OpenTests A U p) :=
  fun p ↦ (A.formCover (Fin p)).openTest_continuousSMul U
local instance signedQuotientMVConstSMul (U : Opens M) : ∀ p,ContinuousConstSMul ℂ (OpenTests A U p) := fun _ ↦ inferInstance

variable (U V : Opens M)

local instance signedQuotientMVCyclesAdd (W : Opens M) (p : ℕ) :
    AddCommGroup (ContinuousDualComplex.cycles (openTestD A Γ W) p) :=
  (ContinuousDualComplex.cycles (openTestD A Γ W) p).addCommGroup
local instance signedQuotientMVCyclesModule (W : Opens M) (p : ℕ) :
    Module ℂ (ContinuousDualComplex.cycles (openTestD A Γ W) p) :=
  (ContinuousDualComplex.cycles (openTestD A Γ W) p).module

variable [SigmaCompactSpace M]

local instance signedQuotientMVHomologyGroup (W : Opens M) (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A Γ hΓ W p) := Submodule.Quotient.addCommGroup _
local instance signedQuotientMVHomologyModule (W : Opens M) (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A Γ hΓ W p) := Submodule.Quotient.module _
local instance signedQuotientMVPairGroup (p : ℕ) :
    AddCommGroup (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  inferInstance
local instance signedQuotientMVPairMonoid (p : ℕ) :
    AddCommMonoid (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  (signedQuotientMVPairGroup A Γ hΓ U V p).toAddCommMonoid
local instance signedQuotientMVPairModule (p : ℕ) :
    Module ℂ (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  inferInstance

def restrictionOnQuotients (p : ℕ) : NativeOpenCurrents.Cohomology A Γ hΓ (U ⊔ V) p →ₗ[ℂ]
    (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) :=
  CohomologyTransport.map (unsignedHomologyEquiv A Γ hΓ n (U ⊔ V) p) (pairCohomologyEquiv A Γ hΓ n U V p)
    (restrictionHomology A Γ hΓ n U V p).hom

def differenceOnQuotients (p : ℕ) :
    (NativeOpenCurrents.Cohomology A Γ hΓ U p × NativeOpenCurrents.Cohomology A Γ hΓ V p) →ₗ[ℂ]
      NativeOpenCurrents.Cohomology A Γ hΓ (U ⊓ V) p :=
  CohomologyTransport.map (pairCohomologyEquiv A Γ hΓ n U V p) (unsignedHomologyEquiv A Γ hΓ n (U ⊓ V) p)
    (differenceHomology A Γ hΓ n U V p).hom



def connectingOnQuotients (p : ℕ) : NativeOpenCurrents.Cohomology A Γ hΓ (U ⊓ V) (p+1) →ₗ[ℂ]
    NativeOpenCurrents.Cohomology A Γ hΓ (U ⊔ V) p :=
  CohomologyTransport.map (unsignedHomologyEquiv A Γ hΓ n (U ⊓ V) (p+1)) (unsignedHomologyEquiv A Γ hΓ n (U ⊔ V) p)
    (connecting A Γ hΓ n U V p).hom

theorem exact_quotients_at_pair (p : ℕ) :
    (restrictionOnQuotients A Γ hΓ n U V p).range=(differenceOnQuotients A Γ hΓ n U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_pair A Γ hΓ n U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_union (p : ℕ) :
    (connectingOnQuotients A Γ hΓ n U V p).range=(restrictionOnQuotients A Γ hΓ n U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_union A Γ hΓ n U V p).moduleCat_range_eq_ker

theorem exact_quotients_at_intersection (p : ℕ) :
    (differenceOnQuotients A Γ hΓ n U V (p+1)).range=(connectingOnQuotients A Γ hΓ n U V p).ker :=
  CohomologyTransport.exact _ _ _ _ _ (exact_at_intersection A Γ hΓ n U V p).moduleCat_range_eq_ker

end ANNS.NativeOpenSignedCurrents
