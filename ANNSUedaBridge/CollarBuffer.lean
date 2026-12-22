module

public import ANNSUedaBridge.CylinderWelding

/-! # ANNS III.3.12. Uniform disks of inversion on a slightly smaller strip. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}


open scoped NNReal

/-- The first condition is global, the analytic one only local.
This makes the inverse independent of the chosen disk. -/
structure Buffer (J : ℂ → ℂ) (z : ℂ) : Prop where
  near : ∀ w, ‖J w - w‖ ≤ 1/10000
  hol : ∀ w, dist w z < 1/50 → DifferentiableAt ℂ J w

theorem Buffer.reg (d : Buffer J z) (hw : w ∈ closedBall z (1/200)) :
    AnalyticAt ℂ J w := by
  have ha : DifferentiableOn ℂ J (ball z (1/50)) :=
    fun v hv => (d.hol v hv).differentiableWithinAt
  exact ha.analyticAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hw))

theorem Buffer.deriv_bound (d : Buffer J z) (hw : w ∈ closedBall z (1/200)) :
    ‖deriv (fun v => J v-v) w‖ ≤ 1/2 := by
  have hs : closedBall w (1/200) ⊆ ball z (1/50) := by
    apply closedBall_subset_ball'
    linarith [mem_closedBall.mp hw]
  have h : DifferentiableOn ℂ (fun v => J v-v) (closedBall w (1/200)) :=
    fun v hv => ((d.hol v (hs hv)).sub (differentiableAt_id)).differentiableWithinAt
  have b := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/200)
    (f := fun v => J v-v) (c := w) (C := 1/10000)
    (by apply DifferentiableOn.diffContOnCl; rw [closure_ball _ (by norm_num)]; exact h)
    (fun x _ => d.near x)
  exact b.trans (by norm_num)

theorem Buffer.nonzero (d : Buffer J z) (hw : w ∈ closedBall z (1/200)) :
    deriv J w ≠ 0 := by
  intro he
  have h := d.deriv_bound hw
  change ‖deriv (J - fun x => x) w‖ ≤ 1/2 at h
  rw [((d.reg hw).differentiableAt.hasDerivAt.sub (hasDerivAt_id' w)).deriv,he] at h
  norm_num at h

theorem Buffer.approx (d : Buffer J z) :
    ApproximatesLinearOn J ((ContinuousLinearEquiv.refl ℂ ℂ) : ℂ →L[ℂ] ℂ)
      (closedBall z (1/200)) (1/2) := by
  intro v hv w hw
  change ‖J v-J w-(v-w)‖ ≤ _
  rw [show J v-J w-(v-w) = (J v-v)-(J w-w) by abel]
  have h := (convex_closedBall z _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => ((d.reg hx).differentiableAt).sub (hasDerivAt_id' x).differentiableAt)
    (fun x hx => d.deriv_bound hx) hw hv
  simpa using h

end Renormalization
end
end ANNS.ChapterIII.Dynamics
