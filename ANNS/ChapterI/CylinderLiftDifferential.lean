module

public import ANNS.ChapterI.CylinderFormSplitting

/-! # Exterior differentiation of horizontal lifts and time wedges

These are identities for mathlib's actual exterior derivative. They hold in
every degree, including degree zero, and supply the calculus for I.8.46.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set ContinuousAlternatingMap

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

theorem horizontal_d_lift {β : ℝ × E → E [⋀^Fin p]→L[ℝ] F} {t : ℝ} {x : E}
    (hβ : DifferentiableAt ℝ β (t,x)) :
    horizontal (extDeriv (fun z ↦ horizontalLift (β z)) (t,x))=
      extDeriv (fun y ↦ β (t,y)) x := by
  have h := horizontal_d ((horizontalLift (E := E) (F := F) (p := p)).differentiableAt.comp (t,x) hβ)
  simpa only [Function.comp_def,horizontal_horizontalLift] using h.symm

theorem timeContraction_d_lift {β : ℝ × E → E [⋀^Fin p]→L[ℝ] F} {z : ℝ × E}
    (hβ : DifferentiableAt ℝ β z) :
    timeContraction (extDeriv (fun y ↦ horizontalLift (β y)) z)=fderiv ℝ β z (1,0) := by
  have hd : fderiv ℝ (fun y ↦ horizontalLift (β y)) z=
      (horizontalLift (E := E) (F := F) (p := p)).comp (fderiv ℝ β z) :=
    ((horizontalLift (E := E) (F := F) (p := p)).hasFDerivAt.comp z hβ.hasFDerivAt).fderiv
  ext v
  change extDeriv (fun y ↦ horizontalLift (β y)) z (Matrix.vecCons (1,0) (fun j ↦ (0,v j)))=_
  rw [extDeriv,hd,alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  have hz (i : Fin p) :
      horizontalLift (fderiv ℝ β z (0,v i))
        (i.succ.removeNth (Matrix.vecCons (1,0) (fun j ↦ (0,v j))))=0 := by
    let : NeZero p := ⟨by have := i.isLt; omega⟩
    change (fderiv ℝ β z (0,v i))
      (fun j ↦ (Matrix.vecCons ((1 : ℝ),(0 : E)) (fun k ↦ ((0 : ℝ),v k)) (i.succ.succAbove j)).2)=0
    exact (fderiv ℝ β z (0,v i)).map_coord_zero 0 (by simp)
  simp only [ContinuousLinearMap.comp_apply,Fin.val_zero,pow_zero,one_smul,
    Matrix.cons_val_zero,Fin.removeNth_zero,Matrix.cons_val_succ,
    hz,smul_zero,Finset.sum_const_zero,add_zero]
  rfl

theorem horizontal_d_timeWedge {β : ℝ × E → E [⋀^Fin p]→L[ℝ] F} {t : ℝ} {x : E}
    (hβ : DifferentiableAt ℝ β (t,x)) :
    horizontal (extDeriv (fun z ↦ timeWedge (β z)) (t,x))=0 := by
  have hη : DifferentiableAt ℝ (fun z ↦ timeWedge (β z)) (t,x) :=
    (timeWedge (E := E) (F := F) (p := p)).differentiableAt.comp (t,x) hβ
  rw [← horizontal_d hη]
  simp only [horizontal_timeWedge]
  simp only [extDeriv,fderiv_const_apply]
  exact (alternatizeUncurryFinCLM ℝ E F).map_zero

theorem timeContraction_d_timeWedge {β : ℝ × E → E [⋀^Fin p]→L[ℝ] F} {t : ℝ} {x : E}
    (hβ : DifferentiableAt ℝ β (t,x)) :
    timeContraction (extDeriv (fun z ↦ timeWedge (β z)) (t,x))=
      -extDeriv (fun y ↦ β (t,y)) x := by
  have hη : DifferentiableAt ℝ (fun z ↦ timeWedge (β z)) (t,x) :=
    (timeWedge (E := E) (F := F) (p := p)).differentiableAt.comp (t,x) hβ
  have h := cylinder_identity hη
  have ht := horizontal_time_deriv hη
  simp only [horizontal_timeWedge] at ht
  have hz : horizontal (fderiv ℝ (fun z ↦ timeWedge (β z)) (t,x) (1,0))=0 :=
    ht.unique (hasDerivAt_const t 0)
  simpa only [timeContraction_timeWedge,hz,add_eq_zero_iff_eq_neg] using h

theorem d_timeWedge {β : ℝ × E → E [⋀^Fin p]→L[ℝ] F} {t : ℝ} {x : E}
    (hβ : DifferentiableAt ℝ β (t,x)) :
    extDeriv (fun z ↦ timeWedge (β z)) (t,x)=
      -timeWedge (extDeriv (fun y ↦ β (t,y)) x) := by
  apply cylinder_form_ext
  · rw [horizontal_d_timeWedge hβ,map_neg,horizontal_timeWedge,neg_zero]
  · rw [timeContraction_d_timeWedge hβ,map_neg,timeContraction_timeWedge]

theorem d_horizontalLift {β : ℝ × E → E [⋀^Fin p]→L[ℝ] F} {t : ℝ} {x : E}
    (hβ : DifferentiableAt ℝ β (t,x)) :
    extDeriv (fun z ↦ horizontalLift (β z)) (t,x)=
      horizontalLift (extDeriv (fun y ↦ β (t,y)) x)+timeWedge (fderiv ℝ β (t,x) (1,0)) := by
  apply cylinder_form_ext
  · rw [horizontal_d_lift hβ,map_add,horizontal_horizontalLift,horizontal_timeWedge,add_zero]
  · rw [timeContraction_d_lift hβ,map_add,timeContraction_horizontalLift,timeContraction_timeWedge,zero_add]

end ANNS.FormHomotopy
