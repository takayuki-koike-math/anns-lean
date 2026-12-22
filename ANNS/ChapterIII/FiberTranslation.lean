module

public import ANNS.ChapterIII.AxisFubini

/-! # ANNS III.2.101. The logarithmic distribution is constant along tangential variables -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

theorem fiber_smooth (i j : Fin 2) (s : ℂ) : ContDiff ℝ ∞ (fiber i j s) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem fiber_compact (he : i ≠ j) (s : ℂ) (φ : Test plane) :
    HasCompactSupport (φ ∘ fiber i j s) := by
  apply (φ.hasCompactSupport.isCompact.image (continuous_apply i)).of_isClosed_subset
    (isClosed_tsupport _)
  have ht : tsupport (φ ∘ fiber i j s) ⊆ fiber i j s ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage _ (fiber_smooth i j s).continuous
  exact fun t hz ↦ ⟨fiber i j s t,ht hz,fiber_fst he s t⟩

theorem fiber_integrable (he : i ≠ j) (s : ℂ) (φ : Test plane) :
    Integrable (φ ∘ fiber i j s) MeasureTheory.volume :=
  (φ.contDiff.continuous.comp (fiber_smooth i j s).continuous).integrable_of_hasCompactSupport
    (fiber_compact he s φ)

theorem directional_integral (he : i ≠ j) (s v : ℂ) (φ : Test plane) :
    (∫ t : ℂ, testDirection plane (v • e i) φ (fiber i j s t)) = 0 := by
  have eq : (fun t ↦ fderiv ℝ (φ ∘ fiber i j s) t v) =
      ⇑(testDirection plane (v • e i) φ) ∘ fiber i j s := by
    funext t
    rw [Function.comp_apply,testDirection_eq,fderiv_comp t
      (φ.contDiff.differentiable (by simp) _) ((fiber_smooth _ _ _).differentiable (by simp) t),
      fiber,(line_deriv _ _ t).fderiv]
    rfl
  have hi : Integrable (fun t ↦ fderiv ℝ (φ ∘ fiber i j s) t v * (1:ℂ)) MeasureTheory.volume := by
    simp only [mul_one]
    rw [eq]
    exact fiber_integrable he _ _
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := MeasureTheory.volume)
    (f := φ ∘ fiber i j s) (g := fun _ ↦ (1 : ℂ)) (v := v)
    hi (by simp) (by simpa only [mul_one] using fiber_integrable he s φ)
    (fun t _ ↦ (φ.contDiff.comp (fiber_smooth i j s)).differentiable (by simp) t)
    (fun _ _ ↦ differentiableAt_const _)
  simpa [← show (fun t ↦ testDirection plane (v • e i) φ (fiber i j s t)) =
    (fun t ↦ fderiv ℝ (φ ∘ fiber i j s) t v) from eq.symm] using ht.symm

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
