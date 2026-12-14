module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic

/-! # The critical-point Hessian chain rule, ANNS Mini-Exercise I.8.10

The second derivative of the coordinate change disappears because the first
derivative of f vanishes. The C² hypotheses hold on actual open chart domains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function
open scoped ContDiff Topology

namespace ANNS.HessianCoordinateChange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def hessian (f : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x

theorem pullback_at_critical {f : E → ℝ} {g : F → E} {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g V)
    (hmap : MapsTo g V U) {x : F} (hx : x ∈ V) (hcrit : fderiv ℝ f (g x)=0)
    (u w : F) :
    hessian (f ∘ g) x u w=hessian f (g x) (fderiv ℝ g x u) (fderiv ℝ g x w) := by
  have hfx := hf.contDiffAt (hU.mem_nhds (hmap hx))
  have hgx := hg.contDiffAt (hV.mem_nhds hx)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hgx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgd₀ := hgx.differentiableAt (by norm_num)
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] (fun y ↦ (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact fderiv_comp y ((hf.contDiffAt (hU.mem_nhds (hmap hy))).differentiableAt (by norm_num))
      ((hg.contDiffAt (hV.mem_nhds hy)).differentiableAt (by norm_num))
  unfold hessian
  rw [he.fderiv_eq]
  have hc : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f (g y)) x := hfd.comp x hgd₀
  rw [fderiv_clm_comp hc hgd]
  have hcomp := fderiv_comp x hfd hgd₀
  change fderiv ℝ (fun y ↦ fderiv ℝ f (g y)) x = _ at hcomp
  rw [hcomp]
  change (fderiv ℝ f (g x)) ((fderiv ℝ (fderiv ℝ g) x u) w) +
    (fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x u)) (fderiv ℝ g x w) = _
  rw [hcrit]
  simp

end ANNS.HessianCoordinateChange
