module

public import ANNS.ChapterI.CylinderHomotopyOperator

/-! # The degree-zero cylinder homotopy identity

There is no negative-degree homotopy term. Integrating the time contraction
of d eta gives exactly the endpoint difference, by the fundamental theorem
of calculus. Smoothness is only required near the time cylinder.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem timeContraction_d_zero (η : ℝ × E → (ℝ × E) [⋀^Fin 0]→L[ℝ] F) (z : ℝ × E) :
    timeContraction (extDeriv η z)=horizontal (fderiv ℝ η z (1,0)) := by
  ext v
  change extDeriv η z (Matrix.vecCons (1,0) (fun i ↦ (0,v i)))=
    fderiv ℝ η z (1,0) (fun i ↦ (0,v i))
  rw [extDeriv,alternatizeUncurryFin_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fin.val_zero,pow_zero,one_smul,
    Matrix.cons_val_zero,Fin.removeNth_zero]
  rfl

variable [CompleteSpace F]

theorem cylinder_homotopy_zero {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {U : Set E}
    {a b : ℝ} {η : ℝ × E → (ℝ × E) [⋀^Fin 0]→L[ℝ] F}
    (hη : ContDiffOn ℝ ∞ η Ω) (hrect : uIcc a b ×ˢ U ⊆ Ω) {x : E} (hx : x ∈ U) :
    cylinderIntegral (extDeriv η) a b x=horizontal (η (b,x))-horizontal (η (a,x)) := by
  have hfd := hη.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  have hc : ContinuousOn (fun t ↦ horizontal (fderiv ℝ η (t,x) (1,0))) (uIcc a b) :=
    (horizontal (E := E) (F := F) (p := 0)).continuous.comp_continuousOn
      ((hfd.continuousOn.clm_apply continuousOn_const).comp
        (continuousOn_id.prodMk continuousOn_const) (fun _ ht ↦ hrect ⟨ht,hx⟩))
  change (∫ t in a..b,timeContraction (extDeriv η (t,x)))=_
  simp_rw [timeContraction_d_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ horizontal_time_deriv
      ((hη.contDiffAt (hΩ.mem_nhds (hrect ⟨ht,hx⟩))).differentiableAt (by simp)))
    hc.intervalIntegrable

end ANNS.FormHomotopy
