module

public import ANNS.ChapterI.SmoothFormPullback
public import ANNS.ChapterI.ExteriorTestDerivative
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Smooth parameter integrals and exterior differentiation

Actual Bochner integration over a compact interval preserves smoothness
of a family of alternating forms. Exterior differentiation commutes with
this integration, proved using differentiation under the integral and the
continuous linear alternation map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Topology

namespace ANNS.FormHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℕ}

local instance : NormedAddCommGroup (E [⋀^Fin p]→L[ℝ] F) := inferInstance
local instance : NormedSpace ℝ (E [⋀^Fin p]→L[ℝ] F) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] (E [⋀^Fin p]→L[ℝ] F)) := inferInstance

def parameterIntegral (β : E → ℝ → E [⋀^Fin p]→L[ℝ] F) (a b : ℝ) (x : E) :
    E [⋀^Fin p]→L[ℝ] F := ∫ t in a..b,β x t

omit [CompleteSpace F] in
theorem parameterIntegral_smooth {U : Set E} (hU : IsOpen U)
    {β : E → ℝ → E [⋀^Fin p]→L[ℝ] F} {a b : ℝ}
    (hβ : ContDiffOn ℝ ∞ β.uncurry (U ×ˢ uIcc a b)) :
    ContDiffOn ℝ ∞ (parameterIntegral β a b) U :=
  hβ.parametric_intervalIntegral hU

theorem parameterIntegral_d {U : Set E} (hU : IsOpen U)
    {β : E → ℝ → E [⋀^Fin p]→L[ℝ] F} {a b : ℝ}
    (hβ : ContDiffOn ℝ 1 β.uncurry (U ×ˢ uIcc a b)) {x : E} (hx : x ∈ U) :
    extDeriv (parameterIntegral β a b) x=
      ∫ t in a..b,extDeriv (fun y ↦ β y t) x := by
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (hU.mem_nhds hx) hβ
  have hDC := (hβ.fderiv_left hU (n := 0)).continuousOn
  have hD : ContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ β y t) x) (uIcc a b) :=
    hDC.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht ↦ ⟨hx,ht⟩)
  have hi : IntervalIntegrable (fun t ↦ fderiv ℝ (fun y ↦ β y t) x) volume a b :=
    hD.intervalIntegrable
  change alternatizeUncurryFin (fderiv ℝ (fun y ↦ ∫ t in a..b,β y t) x)=_
  rw [hd.fderiv]
  exact ((alternatizeUncurryFinCLM ℝ E F).intervalIntegral_comp_comm hi).symm

omit [CompleteSpace F] in
theorem parameterExterior_integrable {U : Set E} (hU : IsOpen U)
    {β : E → ℝ → E [⋀^Fin p]→L[ℝ] F} {a b : ℝ}
    (hβ : ContDiffOn ℝ 1 β.uncurry (U ×ˢ uIcc a b)) {x : E} (hx : x ∈ U) :
    IntervalIntegrable (fun t ↦ extDeriv (fun y ↦ β y t) x) volume a b := by
  have hDC := (hβ.fderiv_left hU (n := 0)).continuousOn
  have hD : ContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ β y t) x) (uIcc a b) :=
    hDC.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht ↦ ⟨hx,ht⟩)
  exact ((alternatizeUncurryFinCLM ℝ E F).continuous.comp_continuousOn hD).intervalIntegrable

end ANNS.FormHomotopy
