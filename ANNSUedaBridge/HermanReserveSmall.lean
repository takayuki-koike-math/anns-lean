module

public import ANNSUedaBridge.HermanReservePayment

/-! # ANNS III.3.11. On the selected window the lift is uniformly close to its translation. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {α β ε H : ℝ} {z : ℂ}

theorem WindowBound.pay (a : WindowBound C α r H D) (c : 256 ≤ C)
    (q : payment * Real.exp (128-C) ≤ ε) (_p : 0 < padded α r) :
    48*padded α r*Real.exp (1-2*Real.pi*(padded α r - (α*H + 10))) ≤ ε/H^3 := by
  have u : 0 < H := by linarith [a.height]
  have t := a.exponential c
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ q
  calc
    _ ≤ 48*(17*Real.exp D) * Real.exp (1-2*Real.pi*(padded α r - (α*H + 10))) *
        (128*Real.exp D)^3 := by gcongr; exact a.start; exact a.finish
    _ = payment * (Real.exp D ^ 4 * Real.exp (1-2*Real.pi*(padded α r - (α*H + 10)))) := by
      unfold payment
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by unfold payment; norm_num)

/-- Input to the analytic step, in the original coordinate. The
target strip of the induced map has half-width H−100. -/
structure Quiet (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (α ε H : ℝ) : Prop where
  irrational : Irrational α
  pos : 0 < α
  small : α < 1
  tall : 100 ≤ H
  tolerance : 0 < ε
  data : Wide V F α (α*H+10)
  close : ∀ z ∈ band (α*H+10), ‖F z - (z+α)‖ ≤ ε/H^3

end Herman
end
end ANNS.ChapterIII.Dynamics
