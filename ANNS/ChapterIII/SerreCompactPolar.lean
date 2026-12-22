module

public import ANNS.ChapterIII.SerrePolarProbes

/-! # ANNS III.2.132. Compactness of dual transition maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5500
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E]

variable {p q : Seminorm ℂ E}

/-- The polar of the p-unit ball is precompact in the stronger seminorm's dual. -/
theorem FiniteNets.polar_totallyBounded (d : FiniteNets p q) (h : p ≤ q) :
    TotallyBounded (polarStep h '' Metric.closedBall (0 : Polar p) 1) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  have ep : 0 < ε/4 := by positivity
  obtain ⟨I,i,a,e⟩ := d.probes h ep
  let : Fintype I := Fintype.ofFinite _
  let S := Metric.closedBall (0 : Polar p) 1
  let f : Polar p → I → ℂ := fun u j => u (gaugeId p (a j))
  have t : TotallyBounded (f '' S) := by
    apply (isCompact_univ_pi (fun j => isCompact_closedBall (0 : ℂ) (p (a j)))).totallyBounded.subset
    rintro _ ⟨u,hu,rfl⟩ j _
    rw [Metric.mem_closedBall,dist_zero_right]
    have b : ‖u‖ ≤ 1 := by simpa [S,Metric.mem_closedBall] using hu
    exact (norm_control p u (a j)).trans (mul_le_of_le_one_left
      (norm_nonneg (gaugeId p (a j))) b)
  obtain ⟨Z,z,k,c⟩ := Metric.finite_approx_of_totallyBounded t _ ep
  let : Finite Z := k.to_subtype
  choose r hr br using fun w : Z => z w.property
  refine ⟨range fun w => polarStep h (r w),finite_range _,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨w,hw,l⟩ := mem_iUnion₂.mp (c (mem_image_of_mem f hu))
  let m : Z := ⟨w,hw⟩
  refine mem_iUnion₂.mpr ⟨_,mem_range_self m,?_⟩
  rw [Metric.mem_ball,dist_eq_norm,← map_sub]
  apply lt_of_le_of_lt (b := 3 * (ε/4)) _ (by linarith)
  apply e
  · have h₁ : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hu
    have h₂ : ‖r m‖ ≤ 1 := by simpa [S,Metric.mem_closedBall] using hr m
    exact (norm_sub_le _ _).trans (by linarith)
  · intro j
    change ‖f u j - f (r m) j‖ ≤ ε/4
    rw [← dist_eq_norm,br]
    exact (dist_le_pi_dist _ _ _).trans (Metric.mem_ball.mp l).le

end ANNS.ChapterIII.SupportDuality
