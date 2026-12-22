module

public import ANNSUedaBridge.WeldingEmbedding

/-! # ANNS III.3.11. A boundary Taylor remainder with first-order control. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

def rem (f : ℂ → ℂ) (d x z : ℂ) := f z - f x - d*(z-x)

theorem rem_diff (h : DiffContOnCl ℂ f U) (d x : ℂ) : DiffContOnCl ℂ (rem f d x) U :=
  (h.sub diffContOnCl_const).sub
    ((differentiableOn_id.sub_const x).const_mul d).diffContOnCl

theorem rem_slope (hx : z ≠ x) : ‖rem f d x z‖ = dist (slope f x z) d * ‖z-x‖ := by
  rw [dist_eq_norm,← norm_mul,sub_mul,slope_def_field,div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  rfl

theorem rem_near (p : HasDerivWithinAt f d U x) (v : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ U, ‖z-x‖ < δ → ‖rem f d x z‖ ≤ ε*‖z-x‖ := by
  obtain ⟨δ,hδ,w⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp p) ε v
  refine ⟨δ,hδ,fun z hz r => ?_⟩
  by_cases h : z = x
  · simp [h,rem]
  rw [rem_slope h]
  rw [← dist_eq_norm] at r
  exact mul_le_mul_of_nonneg_right (w ⟨hz,h⟩ r).le (norm_nonneg _)

theorem lift_rem (p : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ U, ‖z-x‖ < δ →
    ‖rem f d x z‖ ≤ 4*ε*‖z-x‖) : HasDerivWithinAt f d U x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhdsWithin_nhds]
  intro ε h
  obtain ⟨δ,e,a⟩ := p (ε/8) (by positivity)
  refine ⟨δ,e,fun z hz t => ?_⟩
  have q : z ≠ x := hz.2
  have v := a z hz.1 (dist_eq_norm z x ▸ t)
  rw [rem_slope q] at v
  exact lt_of_le_of_lt (le_of_mul_le_mul_right v (norm_pos_iff.mpr (sub_ne_zero.mpr q)))
    (by linarith)

end Welding
end
end ANNS.ChapterIII.Dynamics
