module

public import ANNS.ChapterI.FlatDualFormCoordinates

/-! # The existing dual-form space is the actual primal form space of the dual cocycle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {p : ℕ}

local instance flatDualFormEquiv1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualFormEquiv2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualFormEquiv3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance flatDualFormEquiv4 (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance

def toDualPrimalForms (η : Forms A p) : Primal.Forms (c.dualAdaptedCenters hc A) p := by
  refine ⟨c.toDualPrimalSection hc ((A.formCover (Fin p)).glue η),?_⟩
  intro j
  have h := ((FlatDualCoefficients.formEquiv E (Fin p) r).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    (coordinate_smooth A η (c.dualIndexEquiv hc A j))
  rw [← c.dualAdaptedCenters_chart hc A j] at h
  exact h.congr (fun _ hy ↦ c.toDualPrimalSection_coordinate hc A _ j hy)

def fromDualPrimalForms (η : Primal.Forms (c.dualAdaptedCenters hc A) p) : Forms A p := by
  refine ofSection A (c.fromDualPrimalSection hc η.val) ?_
  intro j
  have h := ((FlatDualCoefficients.formEquiv E (Fin p) r).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    (η.property ((c.dualIndexEquiv hc A).symm j))
  rw [c.dualAdaptedCenters_chart,Equiv.apply_symm_apply] at h
  exact h.congr (fun _ hy ↦ c.fromDualPrimalSection_coordinate hc A η.val j hy)

theorem toDualPrimalForms_fromDualPrimalForms (η : Primal.Forms (c.dualAdaptedCenters hc A) p) :
    c.toDualPrimalForms hc A (c.fromDualPrimalForms hc A η)=η := by
  apply Subtype.ext
  change c.toDualPrimalSection hc ((A.formCover (Fin p)).glue
    (ofSection A (c.fromDualPrimalSection hc η.val) _))=η.val
  rw [glue_ofSection,toDualPrimalSection_fromDualPrimalSection]

theorem fromDualPrimalForms_toDualPrimalForms (η : Forms A p) :
    c.fromDualPrimalForms hc A (c.toDualPrimalForms hc A η)=η := by
  apply (A.formCover (Fin p)).glue_injective
  change (A.formCover (Fin p)).glue (ofSection A
    (c.fromDualPrimalSection hc (c.toDualPrimalSection hc ((A.formCover (Fin p)).glue η))) _)=_
  rw [glue_ofSection,fromDualPrimalSection_toDualPrimalSection]

def dualPrimalFormsEquiv (p : ℕ) : Forms A p ≃ₗ[ℂ] Primal.Forms (c.dualAdaptedCenters hc A) p where
  toFun := c.toDualPrimalForms hc A
  invFun := c.fromDualPrimalForms hc A
  left_inv := c.fromDualPrimalForms_toDualPrimalForms hc A
  right_inv := c.toDualPrimalForms_fromDualPrimalForms hc A
  map_add' η θ := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change (c.dualNativeFiberEquiv hc x) (((A.formCover (Fin p)).globalEvaluation x (η+θ)) v)=
      (c.dualNativeFiberEquiv hc x) (((A.formCover (Fin p)).globalEvaluation x η) v)+
        (c.dualNativeFiberEquiv hc x) (((A.formCover (Fin p)).globalEvaluation x θ) v)
    rw [map_add]
    exact (c.dualNativeFiberEquiv hc x).map_add _ _
  map_smul' z η := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change (c.dualNativeFiberEquiv hc x) (((A.formCover (Fin p)).globalEvaluation x (z • η)) v)=
      z • (c.dualNativeFiberEquiv hc x) (((A.formCover (Fin p)).globalEvaluation x η) v)
    rw [map_smul]
    exact (c.dualNativeFiberEquiv hc x).map_smul z _

end ANNS.CousinData.Cocycle
