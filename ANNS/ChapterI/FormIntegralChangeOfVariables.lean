module

public import ANNS.ChapterI.LocalFormCurrents

/-! # Coordinate and bundle-frame invariance of the actual paired form integral

These are the local overlap identities required for I.8.19. Pullback uses the
actual derivative; the paired form uses the actual tensor contraction and
exterior product. Positivity of the Jacobian is the usual orientation condition.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (ι ⊕ κ) ℝ E) (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def pullbackForm (φ : E → E) (α : E → Form E F ι) (x : E) : Form E F ι :=
  (α (φ x)).compContinuousLinearMap (fderiv ℝ φ x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem wedge_pullbackForm (φ : E → E) (α : E → Form E F ι)
    (η : E → Form E (F →L[ℂ] ℂ) κ) :
    (fun x ↦ wedgeAlgebraic (pullbackForm φ α x) (pullbackForm φ η x)) =
      OrientedTopForm.pullback φ (fun x ↦ wedgeAlgebraic (α x) (η x)) := by
  funext x
  exact wedge_pullback (fderiv ℝ φ x) (α (φ x)) (η (φ x))

theorem paired_integral_pullback (e : OpenPartialHomeomorph E E)
    (he : DifferentiableOn ℝ e e.source)
    (hpos : ∀ x ∈ e.source,0 < (fderiv ℝ e x).det)
    (α : E → Form E F ι) (η : E → Form E (F →L[ℂ] ℂ) κ) :
    OrientedTopForm.integral b μ e.source
      (fun x ↦ wedgeAlgebraic (pullbackForm e α x) (pullbackForm e η x)) =
    OrientedTopForm.integral b μ e.target (fun x ↦ wedgeAlgebraic (α x) (η x)) := by
  rw [wedge_pullbackForm]
  exact OrientedTopForm.integral_pullback b μ e he hpos _

theorem paired_integrable_pullback_iff (e : OpenPartialHomeomorph E E)
    (he : DifferentiableOn ℝ e e.source)
    (hpos : ∀ x ∈ e.source,0 < (fderiv ℝ e x).det)
    (α : E → Form E F ι) (η : E → Form E (F →L[ℂ] ℂ) κ) :
    IntegrableOn (fun x ↦ wedgeAlgebraic (pullbackForm e α x) (pullbackForm e η x) b)
      e.source μ ↔ IntegrableOn (fun x ↦ wedgeAlgebraic (α x) (η x) b) e.target μ := by
  have h := congrArg (fun f ↦ fun x ↦ f x b) (wedge_pullbackForm e α η)
  rw [h]
  exact OrientedTopForm.integrable_pullback_iff b μ e he hpos _

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] [BorelSpace E] in
theorem paired_integral_frame_change (A : E → F ≃L[ℂ] G) (S : Set E)
    (α : E → Form E F ι) (η : E → Form E (F →L[ℂ] ℂ) κ) :
    OrientedTopForm.integral b μ S
      (fun x ↦ wedgeAlgebraic
        (((A x).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap (α x))
        (((dualChange (A x)).restrictScalars ℝ).compContinuousAlternatingMap (η x))) =
      OrientedTopForm.integral b μ S (fun x ↦ wedgeAlgebraic (α x) (η x)) := by
  congr 1
  funext x
  exact wedge_frame_change (A x) (α x) (η x)

end ANNS.ExteriorPairing
