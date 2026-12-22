module

public import ANNSUedaBridge.NewtonScales

/-! # ANNS III.3.13(i). Pass a finite orbit to the next scale and back. -/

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
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

theorem Near.iterate (a : Near u s d M)
    (g : ∀ i : ℕ, i < n → f^[i] z ∈ closedBall 0 s) :
    (moved f u s)^[n] (change u z) = change u (f^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih (fun i hi => g i (by omega)),iterate_succ_apply',
      a.conjugate f (g n (by omega))]

theorem Near.distance (a : Near u s d M) (hz : z ∈ closedBall 0 s) :
    |‖change u z‖-‖z‖| ≤ d/2 := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [change,add_sub_cancel_left]
  exact (a.size _ (a.inside hz)).trans a.small

/-- For n+1 iterates take a single Newton step. The induction hypothesis
keeps the initial n steps inside the domain on both scales. The change
of variable costs at most d/2, leaving another d/2 for the last iterate. -/
theorem Arithmetic.bounded (a : Arithmetic μ N) (n : ℕ)
    (hd : 0 < d) (hd' : d ≤ 1/64) (b : Rotation μ f (radius d) (target N d))
    (hz : ‖z‖ ≤ 1/4 - 2*d) : ‖f^[n] z‖ ≤ 3/8 + 2*d := by
  induction n using Nat.strong_induction_on generalizing f d z with
  | ind n ih =>
    cases n with
    | zero => simpa only [iterate_zero_apply] using (show ‖z‖ ≤ 3/8+2*d by linarith)
    | succ n =>
      obtain ⟨u,q,v⟩ := a.advance hd hd' b
      have w (j : ℕ) (hj : j ≤ n) : f^[j] z ∈ closedBall (0:ℂ) (radius d-3*d) := by
        rw [mem_closedBall_zero_iff]
        have l := ih j (by omega) hd hd' b hz
        unfold radius
        linarith
      have z₀ := q.distance (show z ∈ closedBall 0 (radius d-3*d) from w 0 (Nat.zero_le _))
      have e := q.iterate (n := n) (fun i hi => w i hi.le)
      have h₁ := ih n n.lt_succ_self (half_pos hd) (by linarith) v
        (show ‖change u z‖ ≤ 1/4 - 2*(d/2) by linarith [(abs_le.mp z₀).2])
      rw [e] at h₁
      have h₂ := q.distance (w n le_rfl)
      have h₃ := b.maps a.unit (closedBall_subset_closedBall (sub_le_self _ (by positivity))
        (w n le_rfl))
      rw [iterate_succ_apply']
      linarith [(abs_le.mp h₂).1,target_small N hd (by linarith)]

end Newton
end
end ANNS.ChapterIII.Dynamics
