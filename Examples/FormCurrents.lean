import ANNS.ChapterI.LocalL1FormClasses
import ANNS.ChapterI.FormIntegralChangeOfVariables
import ANNS.ChapterI.SimplexCurrents

/-! Downstream use of genuine one-form pairings on the plane and integration of a segment. -/

noncomputable section
open Set Function MeasureTheory Topology TopologicalSpace
open ANNS.ExteriorPairing
open scoped ContDiff

namespace FormCurrentsExample

abbrev Plane := (Fin 1 ⊕ Fin 1) → ℝ
def basis : Module.Basis (Fin 1 ⊕ Fin 1) ℝ Plane := Pi.basisFun ℝ _

example (α : Plane → Form Plane ℂ (Fin 1))
    (hα : LocallyIntegrableOn α univ volume)
    (η : TestForms (F := ℂ) (κ := Fin 1) (⊤ : Opens Plane)) :
    formCurrent basis volume ⊤ α hα η =
      ∫ x,wedgeAlgebraic (α x) (η x) basis :=
  formCurrent_apply basis volume ⊤ α hα η

-- The locally integrable input is an actual a.e. class of vector-valued one-forms.
example (α : localL1Forms (F := ℂ) (ι := Fin 1) (volume : Measure Plane) ⊤)
    (η : TestForms (F := ℂ) (κ := Fin 1) (⊤ : Opens Plane)) :
    localL1FormCurrent volume ⊤ basis α η =
      ∫ x,wedgeAlgebraic (α.val x) (η x) basis :=
  localL1FormCurrent_apply volume ⊤ basis α η

-- A concrete coordinate translation preserves the paired integral; no Jacobian premise is assumed.
example (c : Plane) (α : Plane → Form Plane ℂ (Fin 1))
    (η : Plane → Form Plane (ℂ →L[ℂ] ℂ) (Fin 1)) :
    ANNS.OrientedTopForm.integral basis volume univ
      (fun x ↦ wedgeAlgebraic
        (pullbackForm (fun y ↦ y+c) α x) (pullbackForm (fun y ↦ y+c) η x)) =
      ANNS.OrientedTopForm.integral basis volume univ (fun x ↦ wedgeAlgebraic (α x) (η x)) := by
  let e : OpenPartialHomeomorph Plane Plane := (Homeomorph.addRight c).toOpenPartialHomeomorph
  apply paired_integral_pullback basis volume e
  · exact (differentiable_id.add_const c).differentiableOn
  · intro x _
    have hd : HasFDerivAt e (ContinuousLinearMap.id ℝ Plane) x := (hasFDerivAt_id x).add_const c
    rw [hd.fderiv]
    change (0 : ℝ) < (LinearMap.id : Plane →ₗ[ℝ] Plane).det
    simp

def segment : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
theorem segment_smooth : ContDiff ℝ 1 segment := by unfold segment; fun_prop

example (η : TestFunction (⊤ : Opens ℝ) (Form ℝ ℂ (Fin 1)) ⊤) :
    ANNS.SimplexCurrents.current segment segment_smooth η =
      ∫ x in ANNS.SimplexCurrents.simplex 1,
        η (segment x) (fun i ↦ fderiv ℝ segment x (Pi.single i 1)) :=
  ANNS.SimplexCurrents.current_apply segment segment_smooth η

example (η : TestFunction (⊤ : Opens ℝ) (Form ℝ ℂ (Fin 1)) ⊤)
    (hη : ∀ y ∈ segment '' ANNS.SimplexCurrents.simplex 1,η y=0) :
    ANNS.SimplexCurrents.current segment segment_smooth η=0 :=
  ANNS.SimplexCurrents.current_vanishes_off_image segment segment_smooth η hη

end FormCurrentsExample
