module

public import ANNS.ChapterIII.PotentialPullback
public import ANNS.ChapterIII.CurrentDolbeault

/-! # ANNS III.2.100. Change of variables for the scalar regular current, with the real Jacobian in (124) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

open Jacobian Transport

variable {F G : H n → H n}

theorem change_variables (h : Biholomorphic F G U V) (k : H n → ℂ) :
    (∫ z in (U : Set _),k z) = ∫ z in (V : Set _),jac G z * k (G z) := by
  have hd (z) (hz : z ∈ V) : HasFDerivWithinAt G (fderiv ℝ G z) (V : Set _) z :=
    ((h.backward z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
    V.isOpen.measurableSet hd h.symm.bijOn.injOn k
  rw [h.symm.bijOn.image_eq] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
  change |LinearMap.det (fderiv ℝ G y).toLinearMap| • k (G y) = _
  rw [formula_124 (h.backward _ hy).differentiableAt,abs_of_nonneg (sq_nonneg _),
    Complex.real_smul,jac,Complex.normSq_eq_norm_sq]

theorem regular_integral (hf : L1 Ω f) (φ : Test Ω) :
    regular MeasureTheory.volume Ω (lift f) φ = ∫ x in (Ω : Set (H n)), lift f x * φ x := by
  have hi : LocallyIntegrableOn (lift f) Ω MeasureTheory.volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp hf
  rw [regular_apply _ hi]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    rw [φ.zero_on_compl hx,Pi.zero_apply,mul_zero])).symm

theorem pull_regular (h : Biholomorphic F G U V) (hf : L1 V f) (hf' : L1 U (f ∘ F)) :
    pullCurrent h (regular MeasureTheory.volume V (lift f) ⊗ₜ[ℂ] 1) =
      (regular MeasureTheory.volume U (lift (f ∘ F)) ⊗ₜ[ℂ] 1) := by
  apply action_ext
  intro φ a
  rw [pullCurrent_action,action_pure,← weightMap_top h,action_basic,
    regular_integral hf,regular_integral hf',change_variables h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
  rw [weightMap_apply h _ _ _ hy,LinearMap.comp_apply,LinearMap.mulRight_apply,
    map_one,lift,lift,Function.comp_apply,h.right hy]
  ring

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
