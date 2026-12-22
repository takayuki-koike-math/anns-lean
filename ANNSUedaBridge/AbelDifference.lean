module

public import ANNSUedaBridge.FatouSectors

/-! # ANNS III.3.16. Differences of forward iterates and derivative control on escaping half-planes. -/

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

/-- At step n the two points are in Half (R+n/2). Only the differences of
the errors need to be summable, not the errors themselves. -/
structure Control (f : ℂ → ℂ) (R : ℝ) (ε : ℕ → ℝ) : Prop where
  hol : AnalyticOnNhd ℂ f (Half R)
  growth : Advances (shift f) R
  vanishes : Tendsto f right (𝓝 0)
  nonneg : ∀ i, 0 ≤ ε i
  summable : Summable ε
  total : ∑' i, ε i ≤ 1/4
  derivative : ∀ i : ℕ, ∀ u ∈ Half (R + i/2), ‖deriv f u‖ ≤ ε i

/-- The defect in the difference of two consecutive pairs of iterates. -/
def defect (f : ℂ → ℂ) (n : ℕ) (x y : ℂ) :=
  f ((shift f)^[n] x) - f ((shift f)^[n] y)

theorem pair_step (f : ℂ → ℂ) (x y : ℂ) (n : ℕ) :
    (shift f)^[n+1] x - (shift f)^[n+1] y =
      ((shift f)^[n] x - (shift f)^[n] y) + defect f n x y := by
  rw [iterate_succ_apply',iterate_succ_apply',defect]
  simp only [shift]
  ring

namespace Control
variable (h : Control f R ε)
include h

theorem partial_sum (n : ℕ) : ∑ i ∈ Finset.range n, ε i ≤ 1/4 :=
  (Summable.sum_le_tsum _ (fun i _ => h.nonneg i) h.summable).trans h.total

theorem lipschitz (hx : x ∈ Half R) (hy : y ∈ Half R) (n : ℕ) :
    ‖defect f n x y‖ ≤ ε n * ‖(shift f)^[n] x - (shift f)^[n] y‖ := by
  have v : Half (R+n/2) ⊆ Half R := half_lower (le_add_of_nonneg_right (by positivity))
  exact (half_convex _).norm_image_sub_le_of_norm_deriv_le
    (fun _ ht => (h.hol _ (v ht)).differentiableAt) (h.derivative n)
    (h.growth.shifts hy n) (h.growth.shifts hx n)

end Control
end Fatou
end
end ANNS.ChapterIII.Dynamics
