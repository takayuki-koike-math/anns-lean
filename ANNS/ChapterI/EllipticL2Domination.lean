module

public import ANNS.ChapterI.RellichPartialDerivative

/-! # Passing pointwise bounds by finite sums to L²

The scalar envelope lives in the same L² space as its arguments. The
lemmas allow pointwise representatives which are specified only a.e.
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

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

def absVector (v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp v).norm.ofReal (K := ℂ)).toLp _

theorem absVector_ae (v : Lp ℂ 2 μ) :
    absVector v =ᵐ[μ] fun x ↦ (‖v x‖ : ℂ) := MemLp.coeFn_toLp _

theorem absVector_norm (v : Lp ℂ 2 μ) : ‖absVector v‖ = ‖v‖ := by
  have h : ∀ᵐ x ∂μ, ‖absVector v x‖ = ‖v x‖ := by
    filter_upwards [absVector_ae v] with x hx
    rw [hx,Complex.norm_of_nonneg (norm_nonneg _)]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.ge))

variable [Fintype ι]

theorem envelope_norm_ae (v : ι → Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ‖(∑ i, absVector (v i) : Lp ℂ 2 μ) x‖ = ∑ i, ‖v i x‖ := by
  filter_upwards [CompactSobolev.sum_ae μ Finset.univ (fun i ↦ absVector (v i))
    (fun i x ↦ (‖v i x‖ : ℂ)) (fun i ↦ absVector_ae _)] with x hx
  rw [hx,← Complex.ofReal_sum,Complex.norm_of_nonneg (by positivity)]

theorem l2_sum_bound (u : Lp ℂ 2 μ) (v : ι → Lp ℂ 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ C * ∑ i, ‖v i x‖) :
    ‖u‖ ≤ C * ∑ i, ‖v i‖ := by
  let w := fun i ↦ absVector (v i)
  calc
    _ ≤ ‖C • (∑ i,w i)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [h,envelope_norm_ae v,Lp.coeFn_smul C (∑ i,w i)] with x hx hy hz
      rw [hz,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hC]
      exact hx.trans_eq (congrArg (C * ·) hy.symm)
    _ = C * ‖∑ i,w i‖ := by rw [norm_smul,Real.norm_of_nonneg hC]
    _ ≤ C * ∑ i, ‖w i‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC
    _ = _ := by simp only [w,absVector_norm]

theorem sum_norm_representatives (v : ι → Lp ℂ 2 μ) {g : ι → X → ℂ}
    (hg : ∀ i, v i =ᵐ[μ] g i) : ∀ᵐ x ∂μ, (∑ i, ‖v i x‖) = ∑ i, ‖g i x‖ := by
  filter_upwards [ae_all_iff.mpr hg] with x hx
  exact Finset.sum_congr rfl (fun i _ ↦ congrArg norm (hx i))

end ANNS.EllipticLocal
