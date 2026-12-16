module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # ANNS II.3.29. The two tangent directions at the crossing -/

@[expose] public section
noncomputable section

open Filter Topology

namespace ANNS.ChapterII

universe u

namespace Crossing

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ → E}

/-- Add the two tangent vectors in a single chart. -/
theorem add_velocity (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (h : a 0 = b 0) {F : E → ℝ} (hF : DifferentiableAt ℝ F (a 0))
    {u v : ℝ} (hu : HasDerivAt (F ∘ a) u 0) (hv : HasDerivAt (F ∘ b) v 0) :
    HasDerivAt (F ∘ fun t ↦ a t + b t - b 0) (u + v) 0 := by
  have hf := hF.hasFDerivAt
  have hg : HasFDerivAt F (fderiv ℝ F (a 0)) (b 0) := h ▸ hf
  let c := fun t ↦ a t + b t - b 0
  have hc : HasFDerivAt F (fderiv ℝ F (a 0)) (c 0) := by simpa [c] using hf
  have H := hc.comp_hasDerivAt 0 ((ha.hasDerivAt.add hb.hasDerivAt).sub_const (b 0))
  rw [map_add, (hf.comp_hasDerivAt 0 ha.hasDerivAt).unique hu,
    (hg.comp_hasDerivAt 0 hb.hasDerivAt).unique hv] at H
  exact H

/-- Appendix pp.875–876. A curve with velocity (1,1) cannot stay on the two axes.
This gives the contradiction directly, without invoking the submersion theorem. -/
theorem no_crossing_chart (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (h : a 0 = b 0) {F : E → ℝ × ℝ} (hF : DifferentiableAt ℝ F (a 0))
    (hzero : ∀ x, (F x).1 * (F x).2 = 0)
    (hx : ∀ᶠ t in 𝓝 0, F (a t) = (t, 0)) (hy : ∀ᶠ t in 𝓝 0, F (b t) = (0, t)) :
    False := by
  have hx' := add_velocity ha hb h hF.fst
    ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq
      (hx.mono fun _ ht ↦ congrArg Prod.fst ht))
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hy.mono fun _ ht ↦ congrArg Prod.fst ht))
  have hy' := add_velocity ha hb h hF.snd
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hx.mono fun _ ht ↦ congrArg Prod.snd ht))
    ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq
      (hy.mono fun _ ht ↦ congrArg Prod.snd ht))
  obtain ⟨t,ht,ht'⟩ := ((hx'.eventually_ne (c := 0) (by simp)).and
    (hy'.eventually_ne (c := 0) (by simp))).exists
  exact mul_ne_zero ht ht' (hzero (a t + b t - b 0))

end Crossing

end ANNS.ChapterII
