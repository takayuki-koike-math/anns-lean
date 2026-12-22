module

public import ANNSUedaBridge.HermanCrossingAxis

/-! # ANNS III.3.11. Cancellation of the integer correction on the real line. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}
theorem Normalizes.along (a : Normalizes V A) (k : ℕ) (x : ℝ) :
    A (((V:CircleDeg1Lift)^k) x) = A x + k := by
  apply A.symm.injective
  rw [a.inverse_iterate,A.symm_apply_apply,A.symm_apply_apply]

def inducedBox (V : CircleDeg1Liftˣ) (F B : ℂ → ℂ) (α : ℝ) (k : ℕ) (z : ℂ) :=
  (k:ℂ) - invFun B (across V F B α k z)

theorem Compatible.inducedBox_axis (c : Compatible V B A) (a : PeriodChart V F B r)
    (s : 1 ≤ r) (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000)
    (h : x ∈ Icc (-1:ℝ) 0) (p : (y:ℂ) ∈ box x r) (j : Fits V α x k) :
    inducedBox V F B α k y = (((c.normal.forward α:CircleDeg1Lift) y):ℂ) := by
  have t : -y ∈ longInterval := by simpa only [neg_re,ofReal_re] using box_input h p
  have l := (q.across_lands e a h p j).1
  rw [c.across_axis a q t,ofReal_re] at l
  rw [inducedBox,c.across_axis a q t,c.inverse a s q.scale_pos l,realCross,
    mul_div_cancel₀ _ q.scale_pos.ne',c.normal.along,c.normal.forward_digit q.pos]
  unfold endpoint digit
  push_cast
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
