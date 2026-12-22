module

public import ANNSUedaBridge.RadiusIdentity

/-! # ANNS III.3.11. Continuity of every individual factor at irrational parameters. -/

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

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}


theorem factors_continuous (h : Irrational α) (n : ℕ) :
    ContinuousAt (fun β => factors β n) α := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases v : 2 ≤ n
    · let F : ℝ → Pair := fun β => (β,fun j => if j < n then factors β j else 0)
      have g : ContinuousAt F α := by
        refine continuousAt_id.prodMk ?_
        apply continuousAt_pi.mpr
        intro j
        by_cases w : j < n
        · simp only [w,ite_true]
          exact ih j w
        simp only [w,ite_false]
        exact continuousAt_const
      have l : (fun β => factors β n) =
          fun β => nonlinear (poly β).coeff (F β).2 n /
            (rot β ^ n - rot β) := by
        funext β
        rw [factors,step,Schroeder.next,ite_eq_right (by omega : n ≠ 0),ite_eq_left v]
        simp only [F,dite_eq_ite,factors]
      rw [l]
      exact ((nonlinear_cont n).continuousAt.comp g).div₀
        ((rotation_cont.pow n).sub rotation_cont).continuousAt ((nonresonance h).sub_ne v)
    interval_cases n
    · have e : (fun β => factors β 0) = fun _ => 0 := by
        funext β
        rw [factors,step];simp [Schroeder.next]
      rw [e];exact continuousAt_const
    have e : (fun β => factors β 1) = fun _ => 1 := by
      funext β
      rw [factors,step];simp [Schroeder.next]
    rw [e]; exact continuousAt_const

end Stability
end
end ANNS.ChapterIII.Dynamics
