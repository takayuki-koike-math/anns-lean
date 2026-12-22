module

public import ANNSUedaBridge.TransferStart

/-! # ANNS III.3.12. Uniform boundedness of iterates throughout the half parameter disk. -/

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


theorem Disk.confined_of_no_hits (d : Disk f R) (hδ : 0 < δ)
    (h : ∀ (n : ℕ) (z : ℂ), Hits f R n z → δ ≤ ‖z‖) : Confined f δ R := by
  suffices ∀ n : ℕ, ContinuousOn f^[n] (ball 0 δ) ∧
      ∀ z ∈ ball (0 : ℂ) δ, Inside f R z n by
    exact fun n _ hx => (this (n+1)).2 _ hx n n.lt_succ_self
  intro n
  induction n with
  | zero => exact ⟨continuousOn_id,fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    have ht : MapsTo f^[n] (ball 0 δ) (ball 0 R) := by
      intro z hz
      apply mem_ball_zero_iff.mpr
      by_contra! h'
      have h0 : ‖f^[n] 0‖ ≤ R := by rw [iterate_fixed d.zero,norm_zero]; exact d.pos.le
      obtain ⟨w,hw,he⟩ := (convex_ball (0 : ℂ) δ).isPreconnected.intermediate_value
        (mem_ball_self hδ) hz ih.1.norm (show R ∈ Icc _ _ from ⟨h0,h'⟩)
      exact (h n w ⟨ih.2 w hw,he⟩).not_gt (mem_ball_zero_iff.mp hw)
    constructor
    · rw [iterate_succ']
      exact d.analytic.continuousOn.comp ih.1 fun _ hx => ball_subset_closedBall (ht hx)
    · exact fun z hz => (ih.2 z hz).snoc (ht hz)

/-- The neighborhood is quantitative and independent of the time of iteration. -/
theorem Family.uniform (d : Family F r R) (hδ : 0 < δ) (hr : δ ≤ R)
    (h : Confined (fun z => F (0,z)) δ R) (ha : ‖a‖ ≤ r/2) :
    Confined (fun z => F (a,z)) (δ^3/R^2) R :=
  (d.disk _ (mem_ball_zero_iff.mpr (ha.trans_lt (half_lt_self d.pos)))).confined_of_no_hits
    (div_pos (pow_pos hδ _) (pow_pos d.radius _)) (fun _ _ => d.separate hδ hr h ha)

end Transfer
end
end ANNS.ChapterIII.Dynamics
