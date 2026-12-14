module

public import ANNS.ChapterI.NativeCompactSupportDual
public import ANNS.ChapterI.NativeDualTopology
public import ANNS.ChapterI.NativeDualHausdorff

/-! # Compact support does not change the original quotient topology on a compact base

This uses the original LF topology on compactly supported forms and the
original C-infinity topology on all forms, not a topology transported along
an algebraic cohomology isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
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

local instance compactSupportTopologyModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactSupportTopologyModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactSupportTopologyModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactSupportTopologyFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance compactSupportTopologySmoothGroup : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance compactSupportTopologySmoothModule : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance compactSupportTopologySmoothTopology : ∀ p,TopologicalSpace (Forms A p) := fun _ ↦ inferInstance
local instance compactSupportTopologyTestGroup : ∀ p,AddCommGroup (OpenTests A ⊤ p) := fun _ ↦ inferInstance
local instance compactSupportTopologyTestModule : ∀ p,Module ℂ (OpenTests A ⊤ p) := fun _ ↦ inferInstance
local instance compactSupportTopologyTestTopology : ∀ p,TopologicalSpace (OpenTests A ⊤ p) := fun _ ↦ inferInstance
local instance compactSupportTopologyTestSmul (p : ℕ) : ContinuousSMul ℂ (OpenTests A ⊤ p) :=
  (A.formCover (Fin p)).openTest_continuousSMul ⊤

instance nativeCompactSupportDeRhamTopologicalAddGroup (p : ℕ) :
    IsTopologicalAddGroup (c.nativeCompactSupportDeRham hc A p) := inferInstance

instance nativeCompactSupportDeRhamContinuousSMul (p : ℕ) :
    ContinuousSMul ℂ (c.nativeCompactSupportDeRham hc A p) := inferInstance

def nativeCompactSupportDeRhamContinuousEquiv (p : ℕ) :
    c.nativeCompactSupportDeRham hc A p ≃L[ℂ] c.nativeDeRham hc A p :=
  (NonnegativeCohomology.cohomologyContinuousEquiv
    (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤)
    (NativeOpenCompact.d_square A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) ⊤)
    (c.nativeDualD hc A) (c.nativeDualD_square hc A)
    (fun p ↦ (A.formCover (Fin p)).openTopOnCompactEquiv)
    (c.compactSupportForget_d hc A) p).trans (c.nativeDualCohomologyContinuousEquiv hc A p)

theorem nativeCompactSupportDeRhamContinuousEquiv_apply (p : ℕ)
    (x : c.nativeCompactSupportDeRham hc A p) :
    c.nativeCompactSupportDeRhamContinuousEquiv hc A p x=c.nativeCompactSupportDeRhamEquiv hc A p x :=
  c.nativeDualCohomologyContinuousEquiv_apply hc A p _

theorem nativeCompactSupportDeRhamContinuousEquiv_classOf (p : ℕ)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) p) :
    c.nativeCompactSupportDeRhamContinuousEquiv hc A p (c.nativeCompactSupportClassOf hc A p η)=
      c.nativeDualClassOf hc A p (c.compactSupportCycleToNative hc A p η) := by
  rw [c.nativeCompactSupportDeRhamContinuousEquiv_apply,c.nativeCompactSupportDeRhamEquiv_classOf]

theorem nativeCompactSupportDeRham_t2_of_finite (p : ℕ)
    [FiniteDimensional ℂ (c.nativeDeRham hc A p)] :
    T2Space (c.nativeCompactSupportDeRham hc A p) := by
  let := c.nativeDeRham_t2_of_finite hc A p
  exact T2Space.of_injective_continuous
    (c.nativeCompactSupportDeRhamContinuousEquiv hc A p).injective
    (c.nativeCompactSupportDeRhamContinuousEquiv hc A p).continuous

end ANNS.CousinData.Cocycle
