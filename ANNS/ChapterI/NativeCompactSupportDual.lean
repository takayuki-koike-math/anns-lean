module

public import ANNS.ChapterI.NativeDualComplex
public import ANNS.ChapterI.NativeOpenCompactMayerVietoris
public import ANNS.ChapterI.BundleCompactTestEquiv

/-! # Actual compact-support dual-coefficient cohomology on a compact base

The continuous identity of LF tests with all smooth forms commutes with the
actual connection. Its cohomology map retains the original representatives
and the degree-zero kernel convention.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

local instance compactSupportDualModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactSupportDualModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactSupportDualModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactSupportDualFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance compactSupportDualSmoothGroup : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance compactSupportDualSmoothModule : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance compactSupportDualTestGroup : ∀ p,AddCommGroup (OpenTests A ⊤ p) := fun _ ↦ inferInstance
local instance compactSupportDualTestModule : ∀ p,Module ℂ (OpenTests A ⊤ p) := fun _ ↦ inferInstance

abbrev nativeCompactSupportDeRham (p : ℕ) :=
  NativeOpenCompact.Cohomology A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ⊤ p

theorem compactSupportForget_d (p : ℕ) (η : OpenTests A ⊤ p) :
    (A.formCover (Fin (p+1))).openTopOnCompactEquiv
      (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤ p η)=
    c.nativeDualD hc A p ((A.formCover (Fin p)).openTopOnCompactEquiv η) := rfl

def nativeCompactSupportDeRhamEquiv (p : ℕ) :
    c.nativeCompactSupportDeRham hc A p ≃ₗ[ℂ] c.nativeDeRham hc A p :=
  (NonnegativeCohomology.cohomologyEquiv
    (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤)
    (NativeOpenCompact.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ⊤)
    (c.nativeDualD hc A) (c.nativeDualD_square hc A)
    (fun p ↦ (A.formCover (Fin p)).openTopOnCompactEquiv.toLinearEquiv)
    (c.compactSupportForget_d hc A) p).trans (c.nativeDualCohomologyEquiv hc A p)

def nativeCompactSupportClassOf (p : ℕ) :=
  NonnegativeCohomology.classOf
    (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤)
    (NativeOpenCompact.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ⊤) p

def compactSupportCycleToNative (p : ℕ)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) p) :
    NonnegativeCohomology.cycles (c.nativeDualD hc A) p :=
  ⟨η.val.val,congrArg Subtype.val η.property⟩

theorem nativeCompactSupportDeRhamEquiv_classOf (p : ℕ)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) p) :
    c.nativeCompactSupportDeRhamEquiv hc A p (c.nativeCompactSupportClassOf hc A p η)=
      c.nativeDualClassOf hc A p (c.compactSupportCycleToNative hc A p η) := rfl

theorem nativeCompactSupportDeRham_finite (p : ℕ)
    [FiniteDimensional ℂ (c.nativeDeRham hc A p)] :
    FiniteDimensional ℂ (c.nativeCompactSupportDeRham hc A p) :=
  (c.nativeCompactSupportDeRhamEquiv hc A p).symm.finiteDimensional

end ANNS.CousinData.Cocycle
