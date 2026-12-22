module

public import ANNSUedaBridge.AbelDifference

/-! # ANNS III.3.16. Uniform Lipschitz bounds for the differences and the summable correction. -/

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

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

namespace Control
variable (h : Control f R ε)
include h

theorem distance (hx : x ∈ Half R) (hy : y ∈ Half R) (n : ℕ) :
    ‖(shift f)^[n] x - (shift f)^[n] y‖ ≤
      (1 + 2 * ∑ i ∈ Finset.range n, ε i) * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have w : ‖(shift f)^[n] x - (shift f)^[n] y‖ ≤ 2 * ‖x-y‖ :=
      ih.trans (mul_le_mul_of_nonneg_right (by linarith [h.partial_sum n]) (norm_nonneg _))
    rw [pair_step,Finset.sum_range_succ]
    refine (norm_add_le _ _).trans ((add_le_add ih ((h.lipschitz hx hy n).trans
      (mul_le_mul_of_nonneg_left w (h.nonneg _)))).trans_eq ?_)
    ring

theorem bound (hx : x ∈ Half R) (hy : y ∈ Half R) (n : ℕ) :
    ‖defect f n x y‖ ≤ ε n * (2 * ‖x-y‖) := by
  exact (h.lipschitz hx hy n).trans (mul_le_mul_of_nonneg_left
    ((h.distance hx hy n).trans (mul_le_mul_of_nonneg_right
      (by linarith [h.partial_sum n]) (norm_nonneg _))) (h.nonneg n))

theorem sum (hx : x ∈ Half R) (hy : y ∈ Half R) :
    Summable (fun n => defect f n x y) :=
  Summable.of_norm_bounded (h.summable.mul_right _) (h.bound hx hy)

theorem close (hx : x ∈ Half R) (hy : y ∈ Half R) :
    ‖∑' n, defect f n x y‖ ≤ ‖x-y‖ / 2 := by
  have w := (h.sum hx hy).norm
  refine (norm_tsum_le_tsum_norm w).trans
    ((w.tsum_le_tsum (h.bound hx hy) (h.summable.mul_right _)).trans ?_)
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right h.total (by positivity)).trans_eq (by ring)

end Control
end Fatou
end
end ANNS.ChapterIII.Dynamics
