module

public import ANNS.ChapterI.ConnectionGaugeCalculus
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! # Pullback and simultaneous coordinate/frame changes for connections -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function
open scoped ContDiff

namespace ANNS.ConnectionForms

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p : ℕ)

theorem action_pullback (L : E' →L[ℝ] E) (η : Form E F p) (A : OneForm E F) :
    action E' F p (η.compContinuousLinearMap L) (A.comp L)=
      (action E F p η A).compContinuousLinearMap L := by
  ext v
  simp only [action_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

theorem covariantExterior_pullback (f : E' → E) (A : E → OneForm E F)
    (η : E → Form E F p) {x : E'} (hη : DifferentiableAt ℝ η (f x))
    (hf : ContDiffAt ℝ ∞ f x) :
    covariantExterior E' F p (fun y ↦ (A (f y)).comp (fderiv ℝ f y))
      (fun y ↦ (η (f y)).compContinuousLinearMap (fderiv ℝ f y)) x=
        (covariantExterior E F p A η (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  rw [covariantExterior,extDeriv_pullback hη hf (by simp),action_pullback]
  rfl

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem differentiableAt_pullback (f : E' → E) (η : E → Form E F p) {x : E'}
    (hη : DifferentiableAt ℝ η (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ (fun y ↦ (η (f y)).compContinuousLinearMap (fderiv ℝ f y)) x := by
  apply DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
  · exact hη.comp x (hf.differentiableAt (by simp))
  · have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by simp)
    exact hd.differentiableAt (by simp)

theorem covariantExterior_changeCoordinates (f : E' → E) (g : E' → (F →L[ℂ] F))
    (A : E' → OneForm E' F) (B : E → OneForm E F) (η : E → Form E F p) {x : E'}
    (hg : DifferentiableAt ℝ g x) (hη : DifferentiableAt ℝ η (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (hAB : ∀ u, fderiv ℝ g x u+(A x u).comp (g x)=
      (g x).comp (B (f x) (fderiv ℝ f x u))) :
    covariantExterior E' F p A
      (fun y ↦ coefficientAction E' F p (g y)
        ((η (f y)).compContinuousLinearMap (fderiv ℝ f y))) x=
      coefficientAction E' F (p+1) (g x)
        ((covariantExterior E F p B η (f x)).compContinuousLinearMap (fderiv ℝ f x)) := by
  rw [covariantExterior_gauge E' F p g A
    (fun y ↦ (B (f y)).comp (fderiv ℝ f y)) _ hg
    (differentiableAt_pullback p f η hη hf) hAB,
    covariantExterior_pullback p f B η hη hf]

end ANNS.ConnectionForms
