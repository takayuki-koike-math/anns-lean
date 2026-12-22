module

public import ANNSUedaBridge.CylinderSeries

/-! # ANNS III.3.12. Solving the small Beltrami system uniformly over all periods. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
variable {W V : ℝ → ℝ} {ι : Type*} {P Q : ι → ℂ → ℂ}


theorem response_identity {P Q R : ℕ → ℂ → ℂ}
    (d : ∀ n, Response A (charges M n) (P n) (Q n) (R n))
    (hp : P 0 = F) (ht : ∀ n, P (n+1) = F * Q n + -(G * P n)) (z : ℂ) :
    (1+G z) * (∑' n, P n z) = F z * (1 + ∑' n, Q n z) := by
  have hs := (charges_sum M).summable
  have h : Summable (fun n => P n z) := .of_norm_bounded hs (fun n => (d n).in_bound _)
  have t : Summable (fun n => Q n z) :=
    .of_norm_bounded (hs.mul_left 3) (fun n => (d n).out_bound _)
  have hu := h.tsum_eq_zero_add
  simp only [ht,hp,Pi.add_apply,Pi.mul_apply,Pi.neg_apply] at hu
  rw [Summable.tsum_add (t.mul_left _) (h.mul_left _).neg,tsum_neg,tsum_mul_left,
    tsum_mul_left] at hu
  linear_combination hu

/-- ∂̄H and ∂H are continuous. The additive correction H is small,
A-periodic, and has a well-defined value at the top of the cylinder. -/
theorem system (hA : 0 < A) (d : Source A M F) (e : Source A M G) (hm : M ≤ 1/8) :
    ∃ P Q H : ℂ → ℂ, Response A (2*M) P Q H ∧
      ∀ z, (1+G z)*P z = F z * (1 + Q z) := by
  obtain ⟨P,Q,R,hp,h0,h⟩ := responses hA d e hm
  have w := Response.sum (charges_sum M).summable hp
  rw [(charges_sum M).tsum_eq] at w
  exact ⟨_,_,_,w,response_identity hp h0 h⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
