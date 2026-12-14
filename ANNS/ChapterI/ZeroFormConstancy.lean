module

public import ANNS.ChapterI.RadialFormHomotopy
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Closed zero-forms are constant on connected open sets -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function ContinuousAlternatingMap
open scoped ContDiff Topology

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem zero_form_fderiv_eq_zero {η : E → E [⋀^Fin 0]→L[ℝ] F} {x : E}
    (h : extDeriv η x=0) : fderiv ℝ η x=0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousAlternatingMap.ext
  intro w
  change fderiv ℝ η x v w=0
  have he := congrArg (fun A : E [⋀^Fin 1]→L[ℝ] F ↦ A (fun _ ↦ v)) h
  have hw : w=(0 : Fin 1).removeNth (fun _ ↦ v) := Subsingleton.elim _ _
  rw [hw]
  simpa [extDeriv,alternatizeUncurryFin_apply] using he

theorem closed_zero_form_constant {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    {η : E → E [⋀^Fin 0]→L[ℝ] F} (hη : ContDiffOn ℝ ∞ η U)
    (hclosed : EqOn (extDeriv η) 0 U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    η x=η y :=
  hU.is_const_of_fderiv_eq_zero hc (hη.differentiableOn (by simp))
    (fun _ hz ↦ zero_form_fderiv_eq_zero (hclosed hz)) hx hy

theorem star_zero_form_constant {U : Set E} (hU : IsOpen U) (hs : StarConvex ℝ 0 U)
    (h0 : (0 : E) ∈ U) {η : E → E [⋀^Fin 0]→L[ℝ] F} (hη : ContDiffOn ℝ ∞ η U)
    (hclosed : EqOn (extDeriv η) 0 U) {x : E} (hx : x ∈ U) : η x=η 0 :=
  closed_zero_form_constant hU (hs.isPathConnected h0).isConnected.isPreconnected hη hclosed hx h0

end ANNS.FormHomotopy
