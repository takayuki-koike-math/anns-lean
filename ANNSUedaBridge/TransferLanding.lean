module

public import ANNSUedaBridge.TransferCritical

/-! # ANNS III.3.12. Finite orbits landing on the boundary. -/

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
namespace Transfer
variable {r R δ s : ℝ} {a b c z w : ℂ} {f g : ℂ → ℂ} {n m : ℕ} {F : ℂ × ℂ → ℂ}


/-- A proper family of disks, all with the same radius. -/
structure Family (F : ℂ × ℂ → ℂ) (r R : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ F (closedBall 0 r ×ˢ closedBall 0 R)
  disk : ∀ t ∈ ball 0 r, Disk (fun z => F (t,z)) R
  multiplier : ∀ t ∈ ball 0 r, ‖deriv (fun z => F (t,z)) 0‖ ≤ 1

/-- A first encounter with the boundary at time n. -/
def Hits (f : ℂ → ℂ) (R : ℝ) (n : ℕ) (z : ℂ) : Prop :=
  Inside f R z n ∧ ‖f^[n] z‖ = R

theorem Hits.pre (h : Hits f R n (f z)) (hz : z ∈ ball 0 R) :
    Hits f R (n+1) z := ⟨h.1.cons hz,h.2⟩
theorem Hits.tail (h : Hits f R (n+1) z) : Hits f R n (f z) := ⟨h.1.tail,h.2⟩
theorem Hits.closed (h : Hits f R n z) : z ∈ closedBall 0 R := by
  cases n with
  | zero => exact mem_closedBall_zero_iff.mpr h.2.le
  | succ _ => exact ball_subset_closedBall h.1.start
theorem Hits.ne (h : Hits f R n z) (d : Disk f R) : z ≠ 0 := by
  rintro rfl
  have he := h.2
  rw [iterate_fixed d.zero,norm_zero] at he
  exact d.pos.ne he
theorem Hits.regular (h : Hits f R n (f z)) (d : Disk f R) (hd : ‖deriv f 0‖ ≤ 1)
    (hz : z ∈ closedBall 0 R) : z ∈ ball 0 R ∧ deriv f z ≠ 0 := by
  have ht := d.inverse_mem hz h.closed
  exact ⟨ht,fun he => (mem_ball_zero_iff.mp (d.trapped hd ht he (n+1))).ne h.2⟩

theorem Family.radius (d : Family F r R) : 0 < R :=
  (d.disk _ (mem_ball_self d.pos)).pos

end Transfer
end
end ANNS.ChapterIII.Dynamics
