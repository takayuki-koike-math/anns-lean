module

public import ANNS.ChapterI.SupportedRegularKernel

/-! # I.8.53. Integration against arbitrary smooth bidual tests -/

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

local instance instSupportedRegularIntegralModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularIntegralModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularIntegralModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance instSupportedRegularIntegralFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance



local instance instSupportedRegularIntegralOpenGroup (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularIntegralOpenModule (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularIntegralOpenTopology (U : Opens M) : ∀ p,TopologicalSpace (OpenTests A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularIntegralPrimalGroup (U : Opens M) : ∀ p,AddCommGroup (Primal.Open.Space A U p) := fun _ ↦ inferInstance
local instance instSupportedRegularIntegralPrimalModule (U : Opens M) : ∀ p,Module ℂ (Primal.Open.Space A U p) := fun _ ↦ inferInstance

variable (p q : ℕ) (h : p+q=n)

local notation "D" => c.dualAdaptedCenters hc A
local notation "X" => Fin n → ℝ

omit [T2Space M] [SigmaCompactSpace M] in
theorem reverse_chart (j : A.Index) :
    ((D).formCover (Fin p)).chart ((c.dualIndexEquiv hc A).symm j) = A.chart j := by
  change (D).chart ((c.dualIndexEquiv hc A).symm j) = _
  rw [c.dualAdaptedCenters_chart, Equiv.apply_symm_apply]

def reverseWeighted (η : Forms A q) (j : A.Index)
    (w : M → ℝ) (hw : Continuous w) (hws : HasCompactSupport w)
    (hU : tsupport w ⊆ (A.chart j).source) :
    Forms D p →L[ℂ] ℂ :=
  ((D).formCover (Fin p)).weightedKernelIntegral (reverseKernel c hc A p q h η) volume
    (reverseKernel_integrable c hc A p q h η) ((c.dualIndexEquiv hc A).symm j) w hw hws
      (by rw [reverse_chart]; exact hU)

omit [T2Space M] [SigmaCompactSpace M] in
theorem reverseWeighted_apply (η : Forms A q) (j : A.Index)
    (w : M → ℝ) (hw : Continuous w) (hws : HasCompactSupport w)
    (hU : tsupport w ⊆ (A.chart j).source) (α : Forms D p) :
    reverseWeighted c hc A p q h η j w hw hws hU α =
      ∫ y in (A.chart j).target, w ((A.chart j).symm y) •
        A.coefficientCover.pairedFormCoefficients (orderedBasis n p q h)
          (c.fromBidualSection hc (((D).formCover (Fin p)).glue α))
          ((A.formCover (Fin q)).glue η) j y := by
  rw [reverseWeighted,SmoothBundle.CoordinateCover.weightedKernelIntegral_apply,
    reverse_chart]
  apply setIntegral_congr_fun (A.chart j).open_target.measurableSet
  intro y hy
  dsimp only
  rw [reverseKernel_apply c hc A p q h η α j hy]

def reverseIntegral (η : Forms A q) (L : Compacts M) :
    StrongDual ℂ (Forms D p) := by
  classical
  let P := OrientedAtlasIntegral.compactPartition A.chart O L
  exact ∑ i : P.Index,reverseWeighted c hc A p q h η (P.chart i)
    (P.weight i) (P.weight i).property.continuous (P.compact i) (P.subordinate i)

theorem reverseIntegral_apply (η : Forms A q) (L : Compacts M) (α : Forms D p) :
    reverseIntegral c hc A O p q h η L α =
      A.coefficientCover.formIntegral (orderedBasis n p q h)
        (c.fromBidualSection hc (((D).formCover (Fin p)).glue α))
        ((A.formCover (Fin q)).glue η) volume O L := by
  simp only [reverseIntegral,sum_apply,reverseWeighted_apply]
  rfl

end ANNS.NativeFixedIntegration
