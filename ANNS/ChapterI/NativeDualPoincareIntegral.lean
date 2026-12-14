module

public import ANNS.ChapterI.NativeDualCompactPoincare

/-! # The native topological Poincare isomorphism is the actual integral -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)
    {κ : Type*} (T : SimplicialStars.Triangulation M κ)

local instance nativeDualPDIntegralModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualPDIntegralModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualPDIntegralModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance nativeDualPDIntegralFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance nativeDualPDIntegralDualFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) ((c.dualLinearCocycle (r := r) hc).NativeFiber
      (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) (Fin p) x) := fun _ ↦ inferInstance
local instance nativeDualPDIntegralSmoothGroup : ∀ p,AddCommGroup (Forms A p) := fun _ ↦ inferInstance
local instance nativeDualPDIntegralSmoothModule : ∀ p,Module ℂ (Forms A p) := fun _ ↦ inferInstance
local instance nativeDualPDIntegralTestGroup : ∀ p,AddCommGroup (OpenTests (c.dualAdaptedCenters hc A) ⊤ p) := fun _ ↦ inferInstance
local instance nativeDualPDIntegralTestModule : ∀ p,Module ℂ (OpenTests (c.dualAdaptedCenters hc A) ⊤ p) := fun _ ↦ inferInstance

theorem nativeDualPoincareContinuousEquiv_integral (p q : ℕ) (h : p+q=n)
    (α : NonnegativeCohomology.cycles (c.nativeDualD hc A) p)
    (η : NonnegativeCohomology.cycles
      (NativeOpenCompact.d (c.dualAdaptedCenters hc A)
        ((c.dualLinearCocycle (r := r) hc).nativeConnection (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A)) ⊤) q) :
    nativeDualPoincareContinuousEquiv c hc A O K T p q h (c.nativeDualClassOf hc A p α)
      ((c.dualLinearCocycle (r := r) hc).nativeCompactSupportClassOf
        (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) q η)=
      NativeRegularCurrent.regularLM (c.dualAdaptedCenters hc A) (orderedBasis n p q h)
        MeasureTheory.volume (c.dualOrientedCover hc A O) K (c.nativeDualCycleToPrimal hc A p α).val
        (((c.dualAdaptedCenters hc A).formCover (Fin q)).openTopEquiv K η.val) := by
  rw [nativeDualPoincareContinuousEquiv_apply]
  change compactSupportPoincareEquivTriangulation (c.dualLinearCocycle (r := r) hc)
    (c.dualLinearCocycle_flat hc) (c.dualAdaptedCenters hc A) (c.dualOrientedCover hc A O) K T p q h
      (c.nativeDualPrimalCohomologyEquiv hc A p (c.nativeDualClassOf hc A p α)) _=_
  rw [c.nativeDualPrimalCohomologyEquiv_classOf,compactSupportPoincareEquivTriangulation_integral]

end ANNS.NativeFixedIntegration
