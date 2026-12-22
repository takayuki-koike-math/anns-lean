module

public import ANNS.ChapterIII.MetricPeakComparison

/-! # ANNS III.2.113. Comparing mollifications in different coordinates at proportional radii. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent Mollifier Representation
open scoped ENNReal
variable {n : ℕ} {U V : Set (H n)} {x y w z : H n} {s t A : ℝ}
    {u : H n → WithBot ℝ} {f : H n → ℝ}
variable {m : ℕ} {W : Set (H m)} {g : H m → ℝ} {v : H m → WithBot ℝ}
    {F : H n → H m}

theorem small_radii {S : Set (H n)} (hs : S ∈ 𝓝 x) (hr : 0 < r) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ j ≥ N, closedBall y (radius r j) ⊆ S := by
  obtain ⟨a,ha,h⟩ := nhds_basis_closedBall.mem_iff.mp hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((radius_tendsto hr).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos ha)))
  refine ⟨N,?_⟩
  filter_upwards [ball_mem_nhds x (half_pos ha)] with y hy
  intro j hj z hz
  have ht : radius r j < a/2 := hN j hj
  exact h (mem_closedBall.mpr ((dist_triangle z y x).trans (by
    linarith [mem_closedBall.mp hz,mem_ball.mp hy])))

theorem scale_change_tail (hU : IsOpen U) (hu : RepOn U f u) (hx : x ∈ U)
    (hW : IsOpen W) (hv : RepOn W g v) (hy : F x ∈ W)
    (hF : ContDiffAt ℝ 1 F x) (hf : LocallyIntegrable f volume)
    (hb : ∀ᶠ z in 𝓝 x, u z ≤ v (F z) + (b : WithBot ℝ))
    (hr : 0 < r) (hs : 0 < s) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ j ≥ N,
      smooth (radius r j) f y ≤ smooth (radius s j) g (F y) + C := by
  obtain ⟨K,T,hT,hK⟩ := hF.exists_lipschitzOnWith
  let A := max 3 (K * r / s)
  have ha : (3:ℝ) ≤ A := le_max_left _ _
  have ha' : (K:ℝ) * r ≤ A * s := (div_le_iff₀ hs).mp (le_max_right _ _)
  obtain ⟨C,R,-,hR,h⟩ := comparison hW hv hy ha
  have ht := ((radius_tendsto hs).mono_right nhdsWithin_le_nhds).const_mul A
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hR))
  obtain ⟨M,hM⟩ := small_radii (inter_mem (inter_mem hT (hU.mem_nhds hx)) hb) hr
  refine ⟨C+b,max M N,?_⟩
  filter_upwards [hM,hF.continuousAt.eventually h,hT] with y hMy hFy hyT
  intro j hj
  obtain ⟨hjM,hjN⟩ := max_le_iff.mp hj
  have hri := radius_pos hr j
  have hs' := hMy j hjM
  obtain ⟨-,hl⟩ := hFy (radius s j) (radius_pos hs j) (le_of_lt (hN j hjN))
  apply smooth_upper hri ((hf.integrableOn_isCompact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  apply rep_le hu (fun _ hz => (hs' (ball_subset_closedBall hz)).1.2)
  intro z hz
  obtain ⟨⟨hzT,-⟩,hbz⟩ := hs' (ball_subset_closedBall hz)
  have hw : F z ∈ closedBall (F y) (A * radius s j) := by
    apply mem_closedBall.mpr
    apply (hK.dist_le_mul _ hzT _ hyT).trans
    apply (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le K.coe_nonneg).trans
    unfold radius
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha' (Plane.eps_pos _).le
  change u z ≤ v (F z) + (b : WithBot ℝ) at hbz
  have h' := add_le_add_left (hl _ hw) (b : WithBot ℝ)
  rw [← WithBot.coe_add,add_assoc] at h'
  exact hbz.trans h'

theorem bound_prefix {Y : Type} [TopologicalSpace Y] {x : Y}
    {f : ℕ → Y → ℝ} (hf : ∀ j, ContinuousAt (f j) x) (N : ℕ) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ j < N, f j y ≤ C := by
  induction N with
  | zero => exact ⟨0,Eventually.of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨max C (f N x + 1),?_⟩
    filter_upwards [hC,(hf N).eventually (gt_mem_nhds (lt_add_one (f N x)))] with y hy hny
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
    · subst j
      exact (le_of_lt hny).trans (le_max_right _ _)
    exact (hy j h).trans (le_max_left _ _)

/-- Uniform on a neighborhood and for the whole sequence, in the original
radii and with no adjustment of the index. -/
theorem scale_change (hU : IsOpen U) (hu : RepOn U f u) (hx : x ∈ U)
    (hW : IsOpen W) (hv : RepOn W g v) (hy : F x ∈ W)
    (hF : ContDiffAt ℝ 1 F x) (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume)
    (hb : ∀ᶠ z in 𝓝 x, u z ≤ v (F z) + (b : WithBot ℝ))
    (hr : 0 < r) (hs : 0 < s) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ j,
      smooth (radius r j) f y ≤ smooth (radius s j) g (F y) + C := by
  obtain ⟨C,N,hN⟩ := scale_change_tail hU hu hx hW hv hy hF hf hb hr hs
  let G := fun j y => smooth (radius r j) f y - smooth (radius s j) g (F y)
  have hG (j) : ContinuousAt (G j) x :=
    (smooth_contDiff (radius_pos hr j) hf).continuous.continuousAt.sub
      ((smooth_contDiff (radius_pos hs j) hg).continuous.continuousAt.comp hF.continuousAt)
  obtain ⟨B,hB⟩ := bound_prefix hG N
  refine ⟨max B C,?_⟩
  filter_upwards [hN,hB] with y hy hby
  intro j
  rcases lt_or_ge j N with hj|hj
  · exact sub_le_iff_le_add'.mp ((hby j hj).trans (le_max_left _ _))
  exact (hy j hj).trans (add_le_add_right (le_max_right _ _) _)

end ANNS.ChapterIII.MetricRegularization

