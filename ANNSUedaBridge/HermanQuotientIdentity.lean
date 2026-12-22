module

public import ANNSUedaBridge.HermanQuotientAxis

/-! # ANNS III.3.11. The corrected complex chart agrees with the exchanged lift. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
def exchangeBox (P : CircleDeg1Liftˣ) (F G B : ℂ → ℂ) (k : ℕ) (w : ℂ) :=
  (k:ℂ) - invFun B (crossing P F G B k w)

theorem Compatible.exchange_axis (c : Compatible P B A) (a : PeriodChart P F B r)
    (s : 1 ≤ r) (q : ReturnPair P Q F G (r+100) b d) (e : d ≤ 1/100000)
    (j : Function.Commute (P:CircleDeg1Lift) (Q:CircleDeg1Lift))
    (i : x ∈ Icc (-1:ℝ) 0) (p : (y:ℂ) ∈ box x r) (h : Suits b x k) :
    exchangeBox P F G B k y = (((exchange c.normal j:CircleDeg1Lift) y):ℂ) := by
  have t : -y ∈ longInterval := by simpa only [neg_re,ofReal_re] using box_input i p
  have l := (q.lands e a i p h).1
  rw [c.crossing_axis a q t,ofReal_re] at l
  rw [exchangeBox,c.crossing_axis a q t,c.inverse a s q.unit l,realCrossing,
    mul_div_cancel₀ _ q.unit.ne',c.normal.along,exchanged]
  push_cast
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
