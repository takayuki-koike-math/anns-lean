module

public import ANNS.ChapterI.ProperSmoothGraph
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # I.8.66. Directional Hessian of a function of squared distance. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.HarmonicGraph

open InnerProductSpace
open scoped InnerProductSpace Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radius (a x : E) := ‖x-a‖^2

omit [InnerProductSpace ℝ E] in
theorem radius_positive {x a : E} (hx : x ≠ a) : 0 < radius a x :=
  pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _

theorem radius_smooth (a : E) : ContDiff ℝ ∞ (radius a) := (contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)

theorem radius_fderiv (a x v : E) :
    fderiv ℝ (radius a) x v=2*⟪x-a,v⟫_ℝ := by
  have h := ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const a).norm_sq
  simp only [id_eq] at h
  unfold radius
  rw [h.fderiv]
  simp [inner_sub_left]

theorem radial_first {g : ℝ → ℝ} {g' : ℝ} {a x : E} (v : E)
    (hg : HasDerivAt g g' (radius a x)) :
    fderiv ℝ (g ∘ radius a) x v=g'*(2*⟪x-a,v⟫_ℝ) := by
  rw [(hg.comp_hasFDerivAt x ((radius_smooth a).differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [radius_fderiv,mul_comm]

theorem radial_second {g g' : ℝ → ℝ} {g'' : ℝ} {a x : E} (v : E)
    (hc : ContDiffAt ℝ ∞ (g ∘ radius a) x)
    (hg : ∀ᶠ s in 𝓝 (radius a x),HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' g'' (radius a x)) :
    iteratedFDeriv ℝ 2 (g ∘ radius a) x ![v,v]=
      4*g''*⟪x-a,v⟫_ℝ^2+2*g' (radius a x)*‖v‖^2 := by
  let f := g ∘ radius a
  have he : (fun y ↦ fderiv ℝ f y v) =ᶠ[𝓝 x]
      fun y ↦ g' (radius a y)*(2*⟪y-a,v⟫_ℝ) := by
    filter_upwards [((radius_smooth a).continuous.tendsto x).eventually hg] with y hy
    exact radial_first v hy
  have h₁ := ((hc.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₂ := h₁.clm_apply (hasFDerivAt_const v x)
  have h₃ := hg'.comp_hasFDerivAt x ((radius_smooth a).differentiable (by simp) x).hasFDerivAt
  have h₄ := ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const a).inner ℝ (hasFDerivAt_const v x)
  have h₅ := h₃.mul ((hasFDerivAt_const (2:ℝ) x).mul h₄)
  have H := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (h₂.unique (h₅.congr_of_eventuallyEq he))
  simp [radius_fderiv] at H
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (g ∘ radius a)) x v v=_
  rw [H]
  ring

end ANNS.HarmonicGraph
