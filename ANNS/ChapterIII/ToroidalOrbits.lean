module

public import ANNS.ChapterIII.ToroidalPrimitive

/-! # ANNS III.2.202. Oriented sums along the orbits of the third period -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

def along (v : ℤ → ℂ) (m : ℤ) : ℂ :=
  Int.inductionOn' (motive:=fun _ => ℂ) m 0 0
    (fun i _ b => b + v i) (fun i _ b => b - v (i-1))

theorem along_zero (v : ℤ → ℂ) : along v 0 = 0 := by
  unfold along
  rw [Int.inductionOn'_self]

theorem along_next (v : ℤ → ℂ) (m : ℤ) : along v (m+1) = along v m + v m := by
  rcases le_or_gt 0 m with h|h
  · unfold along
    rw [Int.inductionOn'_add_one h]
  have e : along v (m+1-1) = along v (m+1) - v (m+1-1) := by
    unfold along
    rw [Int.inductionOn'_sub_one (show m+1 ≤ 0 by omega)]
  rw [add_sub_cancel_right] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

theorem by_step (P : ℤ → Prop) (p : P 0) (e : ∀ m,P (m+1) ↔ P m) (m : ℤ) : P m := by
  refine Int.inductionOn' m 0 p (fun i _ h => (e i).mpr h) (fun i _ h => (e _).mp ?_)
  rwa [sub_add_cancel]

theorem along_shift (v : ℤ → ℂ) (m n : ℤ) :
    along v (m+n) = along (fun i => v (i+n)) m + along v n := by
  induction m using by_step with
  | p => rw [zero_add,along_zero,zero_add]
  | e k =>
    rw [show k+1+n = k+n+1 by omega,along_next,along_next,add_right_comm _ (v (k+n))]
    simp only [add_left_inj]

theorem along_analytic (v : ℤ → E → ℂ) (h : ∀ i, AnalyticAt ℂ (v i) x) (m : ℤ) :
    AnalyticAt ℂ (fun z => along (fun i => v i z) m) x := by
  induction m using by_step with
  | p => simp only [along_zero]; exact analyticAt_const
  | e k =>
    simp only [along_next]
    exact ⟨fun j => by exact (j.sub (h k)).congr (Eventually.of_forall fun z => add_sub_cancel_right _ _),
      fun j => j.add (h k)⟩

end ANNS.ChapterIII.Kazama.Toroidal
