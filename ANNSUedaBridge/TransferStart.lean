module

public import ANNSUedaBridge.TransferContinuation

/-! # ANNS III.3.12. Separation of preimages of the boundary from the fixed point. -/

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


/-- All iterates starting in the inner disk stay in the outer disk. -/
def Confined (f : ℂ → ℂ) (δ R : ℝ) : Prop :=
  ∀ n : ℕ, MapsTo f^[n] (ball 0 δ) (ball 0 R)

theorem Confined.regular (h : Confined f δ R) (hf : AnalyticOnNhd ℂ f (ball 0 R)) (n : ℕ) :
    AnalyticOnNhd ℂ f^[n] (ball 0 δ) := by
  induction n with
  | zero => exact fun _ _ => analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact hf.comp ih (h n)

theorem Confined.small (h : Confined f δ R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hz : f 0 = 0) (n : ℕ) (ha : a ∈ ball 0 δ) : ‖f^[n] a‖ ≤ R / δ * ‖a‖ := by
  have he := iterate_fixed hz n
  have ht : MapsTo f^[n] (ball 0 δ) (closedBall (f^[n] 0) R) := by
    rw [he]
    exact fun _ hx => ball_subset_closedBall (h n hx)
  simpa only [he,dist_zero_right] using Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (h.regular (hf.analyticOnNhd isOpen_ball) n).differentiableOn ht ha

theorem Family.separate (d : Family F r R) (hδ : 0 < δ) (hr : δ ≤ R)
    (h : Confined (fun z => F (0,z)) δ R) (ha : ‖a‖ ≤ r/2)
    (hz : Hits (fun w => F (a,w)) R n z) : δ^3 / R^2 ≤ ‖z‖ := by
  cases n with
  | zero =>
    have h' : ‖z‖ = R := hz.2
    rw [h',div_le_iff₀ (pow_pos d.radius _)]
    exact (pow_le_pow_left₀ hδ.le hr 3).trans_eq (by ring)
  | succ n =>
    obtain ⟨k,hk,hka,hkt⟩ := d.move
      (mem_ball_zero_iff.mpr (ha.trans_lt (half_lt_self d.pos))) hz
    have hk₀ := hkt 0 (mem_ball_self d.pos)
    have hle : δ ≤ ‖k 0‖ := le_of_not_gt fun h' =>
      (mem_ball_zero_iff.mp (h (n+1) (mem_ball_zero_iff.mpr h'))).ne hk₀.2
    rw [← hka]
    exact lower_bound hk.differentiableOn (fun t ht => (hkt t ht).1.start)
      (fun t ht => (hkt t ht).ne (d.disk t ht)) d.pos ha hδ hle

end Transfer
end
end ANNS.ChapterIII.Dynamics
