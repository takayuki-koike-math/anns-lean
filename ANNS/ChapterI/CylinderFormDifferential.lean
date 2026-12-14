module

public import ANNS.ChapterI.ConstantCartanFormula

/-! # The actual differential-form identity on a time cylinder

Horizontal restriction and contraction with the time vector are continuous
linear maps on alternating forms. Cartan's proved identity gives the time
derivative of the horizontal form as contraction of d eta plus d of the
time contraction. This is the differential identity used in I.8.42.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

def horizontal : ((ℝ × E) [⋀^Fin p]→L[ℝ] F) →L[ℝ] (E [⋀^Fin p]→L[ℝ] F) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)

theorem horizontal_apply (η : (ℝ × E) [⋀^Fin p]→L[ℝ] F) (v : Fin p → E) :
    horizontal η v=η (fun i ↦ (0,v i)) := rfl

def timeContraction : ((ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) →L[ℝ]
    (E [⋀^Fin p]→L[ℝ] F) := horizontal.comp (interior (1,0))

theorem timeContraction_apply (η : (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) :
    timeContraction η=horizontal (interior (1,0) η) := rfl

theorem slice_hasFDeriv (t : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (t,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
  (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)

theorem time_hasDeriv (x : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s,x)) (1,0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

theorem horizontal_pullback (η : (ℝ × E) → (ℝ × E) [⋀^Fin p]→L[ℝ] F) (t : ℝ) :
    (fun x ↦ horizontal (η (t,x)))=FormPullback.pullback (fun x : E ↦ (t,x)) η := by
  funext x
  rw [FormPullback.pullback,(slice_hasFDeriv t x).fderiv]
  rfl

theorem horizontal_d {η : (ℝ × E) → (ℝ × E) [⋀^Fin p]→L[ℝ] F} {t : ℝ} {x : E}
    (hη : DifferentiableAt ℝ η (t,x)) :
    extDeriv (fun y ↦ horizontal (η (t,y))) x=horizontal (extDeriv η (t,x)) := by
  rw [horizontal_pullback,FormPullback.pullback_extDeriv _ _ hη (by fun_prop)]
  rw [← horizontal_pullback]

theorem horizontal_time_deriv {η : (ℝ × E) → (ℝ × E) [⋀^Fin p]→L[ℝ] F} {t : ℝ} {x : E}
    (hη : DifferentiableAt ℝ η (t,x)) :
    HasDerivAt (fun s ↦ horizontal (η (s,x))) (horizontal (fderiv ℝ η (t,x) (1,0))) t := by
  have ht := hη.hasFDerivAt.comp_hasDerivAt t (time_hasDeriv x t)
  simpa only [Function.comp_def] using
    (horizontal (E := E) (F := F) (p := p)).hasFDerivAt.comp_hasDerivAt t ht

theorem cylinder_identity {η : (ℝ × E) → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    {t : ℝ} {x : E} (hη : DifferentiableAt ℝ η (t,x)) :
    timeContraction (extDeriv η (t,x))+extDeriv (fun y ↦ timeContraction (η (t,y))) x=
      horizontal (fderiv ℝ η (t,x) (1,0)) := by
  have hi : DifferentiableAt ℝ (fun y ↦ interior (1,0) (η y)) (t,x) :=
    (interior (F := F) (p := p) (1,0)).differentiableAt.comp (t,x) hη
  change horizontal (interior (1,0) (extDeriv η (t,x)))+
    extDeriv (fun y ↦ horizontal (interior (1,0) (η (t,y)))) x=_
  rw [horizontal_d hi,← map_add,cartan_constant hη]

end ANNS.FormHomotopy
