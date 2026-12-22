module

public import ANNSUedaBridge.StabilitySequence
public import ANNSUedaBridge.WeldingSmoothBoundary

/-! # ANNS III.3.11. A normalized solution on an open disk, without assumptions on the image. -/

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
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

structure Disc (α : ℝ) (r : ℝ) (h : ℂ → ℂ) : Prop where
  pos : 0 < r
  lin : Linearizing (Quadratic.family α) (rot α) h
  hol : AnalyticOnNhd ℂ h (ball 0 r)

def Available (α r : ℝ) : Prop := ∃ h, Disc α r h

theorem Disc.shrink (a : Disc α r h) (p : 0 < s) (l : s ≤ r) : Disc α s h :=
  ⟨p,a.lin,fun _ hz => a.hol _ (ball_subset_ball l hz)⟩

theorem Available.shrink (a : Available α r) (p : 0 < s) (l : s ≤ r) : Available α s :=
  a.imp (fun _ v => v.shrink p l)

theorem mul_mem (m : x ∈ rim) (u : z ∈ ball (0:ℂ) r) : x*z ∈ ball (0:ℂ) r :=
  mem_ball_zero_iff.mpr ((unit_norm m z).trans_lt (mem_ball_zero_iff.mp u))

theorem Disc.equation (a : Disc α r h) (u : z ∈ ball (0:ℂ) r) :
    Quadratic.family α (h z) = h (rot α*z) := by
  have c : AnalyticOnNhd ℂ (Quadratic.family α ∘ h) (ball 0 r) :=
    fun w hw => (polynomial_hol α univ _ (mem_univ _)).comp (a.hol _ hw)
  have t : AnalyticOnNhd ℂ (h ∘ rotBy (rot α)) (ball 0 r) :=
    fun w hw => (a.hol _ (mul_mem (rot_norm α) hw)).comp (analyticAt_const.mul analyticAt_id)
  exact c.eqOn_of_preconnected_of_eventuallyEq t (convex_ball _ _).isPreconnected
    (mem_ball_self a.pos) a.lin.equation u

theorem Disc.iterate (a : Disc α r h) (u : z ∈ ball (0:ℂ) r) (n : ℕ) :
    (Quadratic.family α)^[n] (h z) = h (rot α ^ n * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,a.equation (mul_mem (rim_pow (rot_norm α) n) u),
      pow_succ',mul_assoc]

end Stability
end
end ANNS.ChapterIII.Dynamics
