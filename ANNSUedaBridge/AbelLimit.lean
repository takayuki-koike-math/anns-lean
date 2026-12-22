module

public import ANNSUedaBridge.AbelDistortion

/-! # ANNS III.3.16. Normalized limits and injectivity on the half-plane. -/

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

/-- Difference limit with a fixed second argument. -/
def potential (f : ℂ → ℂ) (y x : ℂ) := x - y + ∑' n, defect f n x y

theorem partial_identity (f : ℂ → ℂ) (x y : ℂ) (n : ℕ) :
    (shift f)^[n] x - (shift f)^[n] y = x - y + ∑ i ∈ Finset.range n, defect f i x y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pair_step,ih,Finset.sum_range_succ,add_assoc]

namespace Control
variable (h : Control f R ε)
include h

theorem limit (hx : x ∈ Half R) (hy : y ∈ Half R) :
    Tendsto (fun n : ℕ => (shift f)^[n] x - (shift f)^[n] y) atTop (𝓝 (potential f y x)) := by
  simp only [partial_identity]
  exact ((h.sum hx hy).hasSum.tendsto_sum_nat).const_add _

theorem difference (hw : w ∈ Half R) (hx : x ∈ Half R) (hy : y ∈ Half R) :
    potential f w x - potential f w y = potential f y x := by
  apply tendsto_nhds_unique _ (h.limit hx hy)
  apply ((h.limit hx hw).sub (h.limit hy hw)).congr'
  exact Eventually.of_forall fun _ => sub_sub_sub_cancel_right _ _ _

theorem injective (hw : w ∈ Half R) : InjOn (potential f w) (Half R) := by
  intro x hx y hy e
  have v := h.difference hw hx hy
  rw [e,sub_self,potential] at v
  have t := h.close hx hy
  rw [eq_neg_of_add_eq_zero_right v.symm,norm_neg] at t
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))

end Control
end Fatou
end
end ANNS.ChapterIII.Dynamics
