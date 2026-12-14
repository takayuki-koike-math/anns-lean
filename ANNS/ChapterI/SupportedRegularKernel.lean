module

public import ANNS.ChapterI.NativePoincareTheorem

/-! # I.8.53. The kernel defining a compact current on all smooth tests -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance instSupportedRegularKernelModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularKernelModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularKernelModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularKernelFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedRegularKernelOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularKernelOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularKernelOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularKernelPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularKernelPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

open ExteriorPairing

variable (p q : ℕ) (h : p+q=n)

local notation "D" => c.dualAdaptedCenters hc A
local notation "X" => Fin n → ℝ

/-- Reverse the continuous coefficient pairing after decoding the bidual frame. -/
def reverseCoefficient (r : ℕ) :
    ConnectionForms.Form (Fin n → ℝ) ((Fin r → ℂ) →L[ℂ] ℂ) q →L[ℂ]
      ((Fin (DualFormBundle.rank (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) → ℂ) →L[ℂ] ℂ) :=
  ((coefficient (F := Fin r → ℂ) (orderedBasis n p q h)).comp
    ((FlatDualCoefficients.formEquiv (Fin n → ℝ) (Fin p) r).toContinuousLinearMap.comp
      (DualFormBundle.modelEquiv (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)).symm.toContinuousLinearMap)).flip

def reverseKernel (η : Forms A q) (j : (D).Index) (y : X) :=
  reverseCoefficient p q h r
    (coordinate A ((A.formCover (Fin q)).glue η) (c.dualIndexEquiv hc A j) y)

omit [T2Space M] [SigmaCompactSpace M] in
theorem reverseKernel_integrable (η : Forms A q) (j : (D).Index) :
    LocallyIntegrableOn (reverseKernel c hc A p q h η j) ((D).chart j).target volume := by
  rw [c.dualAdaptedCenters_chart]
  exact ((reverseCoefficient p q h r).continuous.comp_continuousOn
      (coordinate_smooth A η (c.dualIndexEquiv hc A j)).continuousOn).locallyIntegrableOn
        (A.chart _).open_target.measurableSet

omit [T2Space M] [SigmaCompactSpace M] in
theorem reverseKernel_apply (η : Forms A q) (α : Forms D p)
    (j : A.Index) {y : X} (hy : y ∈ (A.chart j).target) :
    ((D).formCover (Fin p)).kernelValue (reverseKernel c hc A p q h η) α
        ((c.dualIndexEquiv hc A).symm j) y =
      A.coefficientCover.pairedFormCoefficients (orderedBasis n p q h)
        (c.fromBidualSection hc (((D).formCover (Fin p)).glue α))
        ((A.formCover (Fin q)).glue η) j y := by
  have hy' : y ∈ ((D).chart ((c.dualIndexEquiv hc A).symm j)).target := by
    rw [c.dualAdaptedCenters_chart, Equiv.apply_symm_apply]
    exact hy
  let k := (c.dualIndexEquiv hc A).symm j
  change coefficient (orderedBasis n p q h)
    (FlatDualCoefficients.formEquiv (Fin n → ℝ) (Fin p) r
      ((DualFormBundle.modelEquiv (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)).symm
        (((D).formCover (Fin p)).coordinateValue α k y)))
    (coordinate A ((A.formCover (Fin q)).glue η) (c.dualIndexEquiv hc A k) y) =
      wedgeAlgebraic (Primal.coordinate A (c.fromBidualSection hc (((D).formCover (Fin p)).glue α)) j y)
        (coordinate A ((A.formCover (Fin q)).glue η) j y) (orderedBasis n p q h)
  rw [← coordinate_eq_model D α k hy', c.fromBidualSection_coordinate hc A _ j hy,
      coefficient_eq_wedge,show c.dualIndexEquiv hc A k = j from Equiv.apply_symm_apply _ _]

end ANNS.NativeFixedIntegration
