module

public import ANNS.ChapterI.EllipticL2Domination

/-! # L² envelopes for variable-coefficient errors

These inequalities compare arbitrary representatives by almost everywhere
domination. The envelopes are used both for coefficient perturbations and
for the lower-order commutators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem absVector_add_ae (u v : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ‖(absVector u + absVector v : Lp ℂ 2 μ) x‖ = ‖u x‖ + ‖v x‖ := by
  filter_upwards [Lp.coeFn_add (absVector u) (absVector v),absVector_ae u,absVector_ae v]
    with x hx hu hv
  rw [hx,Pi.add_apply,hu,hv,← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]

theorem l2_add_bound (u v w : Lp ℂ 2 μ)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖ + ‖w x‖) :
    ‖u‖ ≤ ‖v‖ + ‖w‖ := by
  have he : ‖u‖ ≤ ‖absVector v + absVector w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h,absVector_add_ae v w] with x hx hv
    exact hx.trans_eq hv.symm
  simpa only [absVector_norm] using he.trans (norm_add_le _ _)

variable {ι : Type*} [Fintype ι]

theorem l2_perturb_bound (u v : Lp ℂ 2 μ) (w : ι → Lp ℂ 2 μ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖ + δ * ∑ i, ‖w i x‖) :
    ‖u‖ ≤ ‖v‖ + δ * ∑ i, ‖w i‖ := by
  let W := ∑ i,absVector (w i)
  have hb : ‖W‖ ≤ ∑ i, ‖w i‖ := by
    simpa only [absVector_norm] using norm_sum_le Finset.univ (fun i ↦ absVector (w i))
  have he : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖ + ‖(δ • W : Lp ℂ 2 μ) x‖ := by
    filter_upwards [h,envelope_norm_ae w,Lp.coeFn_smul δ W] with x hx hy hz
    rw [hz,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hδ]
    exact hx.trans_eq (congrArg (fun t ↦ ‖v x‖ + δ * t) hy.symm)
  apply (l2_add_bound u v _ he).trans
  rw [norm_smul,Real.norm_of_nonneg hδ]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb hδ) _

end ANNS.EllipticLocal
