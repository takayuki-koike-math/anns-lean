module

public import ANNSUedaBridge.HermanQuotientIdentity

/-! # ANNS III.3.11. A holomorphic representative on each box meeting a fundamental interval. -/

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
theorem Compatible.exchange_chart (c : Compatible P B A) (a : PeriodChart P F B r)
    (s : 1 ≤ r) (q : ReturnPair P Q F G (r+100) b d) (e : d ≤ 1/100000)
    (j : Function.Commute (P:CircleDeg1Lift) (Q:CircleDeg1Lift))
    (i : x ∈ Icc (-1:ℝ) 0) (h : Suits b x k) :
    BoxChart (exchange c.normal j) b x r (exchangeBox P F G B k) := by
  have l (w) (p : w ∈ box x r) := q.lands e a i p h
  refine ⟨?_,?_,fun _ p => c.exchange_axis a s q e j i p h⟩
  · intro w p
    exact analyticAt_const.sub
      ((a.undo (short_inside (l w p).1) (l w p).2).1.comp (q.control e a i p h.1).1)
  intro w p
  have m : (k:ℝ) ≤ 2 := by exact_mod_cast h.1
  rw [exchangeBox,show (w+(b:ℂ)) = k-predicted b k w by unfold predicted; ring,
    sub_sub_sub_cancel_left,norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (crossing P F G B k w) _).trans
  linarith [(q.control e a i p h.1).2,(a.undo (short_inside (l w p).1) (l w p).2).2.1]
end Herman
end
end ANNS.ChapterIII.Dynamics
