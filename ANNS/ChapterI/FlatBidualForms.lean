module

public import ANNS.ChapterI.FlatBidualCoordinates

/-! # The canonical bidual map identifies actual smooth form spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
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

local instance bidualFormsModelGroup (k : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance bidualFormsModelComplex (k : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance bidualFormsModelReal (k : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin k)) := inferInstance
local instance bidualFormsFiberGroup (k : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := E) ((c.dualLinearCocycle (r := r) hc).NativeFiber
      (F := Fin r → ℂ) (c.dualLinearCocycle_flat hc)) (Fin k) x) := fun _ ↦ inferInstance

def toBidualForms (α : Primal.Forms A p) : Forms (c.dualAdaptedCenters hc A) p := by
  refine ofSection (c.dualAdaptedCenters hc A) (c.toBidualSection hc α.val) ?_
  intro j
  have h := ((FlatDualCoefficients.formEquiv E (Fin p) r).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    (α.property (c.dualIndexEquiv hc A j))
  rw [← c.dualAdaptedCenters_chart hc A j] at h
  exact h.congr (fun _ hy ↦ c.toBidualSection_coordinate hc A _ j hy)

def fromBidualForms (η : Forms (c.dualAdaptedCenters hc A) p) : Primal.Forms A p := by
  refine ⟨c.fromBidualSection hc (((c.dualAdaptedCenters hc A).formCover (Fin p)).glue η),?_⟩
  intro j
  have h := ((FlatDualCoefficients.formEquiv E (Fin p) r).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
    (coordinate_smooth (c.dualAdaptedCenters hc A) η ((c.dualIndexEquiv hc A).symm j))
  rw [c.dualAdaptedCenters_chart,Equiv.apply_symm_apply] at h
  exact h.congr (fun _ hy ↦ c.fromBidualSection_coordinate hc A _ j hy)

theorem fromBidualForms_toBidualForms (α : Primal.Forms A p) :
    c.fromBidualForms hc A (c.toBidualForms hc A α)=α := by
  apply Subtype.ext
  change c.fromBidualSection hc (((c.dualAdaptedCenters hc A).formCover (Fin p)).glue
    (ofSection (c.dualAdaptedCenters hc A) (c.toBidualSection hc α.val) _))=α.val
  rw [glue_ofSection,fromBidualSection_toBidualSection]

theorem toBidualForms_fromBidualForms (η : Forms (c.dualAdaptedCenters hc A) p) :
    c.toBidualForms hc A (c.fromBidualForms hc A η)=η := by
  apply ((c.dualAdaptedCenters hc A).formCover (Fin p)).glue_injective
  change ((c.dualAdaptedCenters hc A).formCover (Fin p)).glue (ofSection (c.dualAdaptedCenters hc A)
    (c.toBidualSection hc (c.fromBidualSection hc (((c.dualAdaptedCenters hc A).formCover (Fin p)).glue η))) _)=_
  rw [glue_ofSection,toBidualSection_fromBidualSection]

def bidualFormsEquiv (p : ℕ) : Forms (c.dualAdaptedCenters hc A) p ≃ₗ[ℂ] Primal.Forms A p where
  toFun := c.fromBidualForms hc A
  invFun := c.toBidualForms hc A
  left_inv := c.toBidualForms_fromBidualForms hc A
  right_inv := c.fromBidualForms_toBidualForms hc A
  map_add' η θ := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change FlatDualCoefficients.coordinates r
      ((((c.dualAdaptedCenters hc A).formCover (Fin p)).globalEvaluation x (η+θ)) v)=
      FlatDualCoefficients.coordinates r
        ((((c.dualAdaptedCenters hc A).formCover (Fin p)).globalEvaluation x η) v)+
      FlatDualCoefficients.coordinates r
        ((((c.dualAdaptedCenters hc A).formCover (Fin p)).globalEvaluation x θ) v)
    rw [map_add]
    exact (FlatDualCoefficients.coordinates r).map_add _ _
  map_smul' z η := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change FlatDualCoefficients.coordinates r
      ((((c.dualAdaptedCenters hc A).formCover (Fin p)).globalEvaluation x (z • η)) v)=
      z • FlatDualCoefficients.coordinates r
        ((((c.dualAdaptedCenters hc A).formCover (Fin p)).globalEvaluation x η) v)
    rw [map_smul]
    exact (FlatDualCoefficients.coordinates r).map_smul z _

end ANNS.CousinData.Cocycle
