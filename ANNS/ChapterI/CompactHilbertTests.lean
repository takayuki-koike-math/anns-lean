module

public import ANNS.ChapterI.EllipticEstimateCore

/-! # Total boundedness detected by compact families of Hilbert space tests

Finite-dimensional approximation takes place in the target of the
analysis map. Its centers are lifted back into the original set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology

namespace ANNS.CompactSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem finite_tests {S : Set H} {B : ℝ} (hb : ∀ u ∈ S, ‖u‖ ≤ B)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ T : Set H, T.Finite ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ S, ∀ v ∈ S, (∀ x ∈ T, ‖inner ℂ x (u-v)‖ ≤ δ) → ‖u-v‖ < ε) :
    TotallyBounded S := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨T,hT,δ,hδ,h⟩ := hc ε hε
  let : Fintype T := hT.fintype
  let G : H →L[ℂ] (T → ℂ) := ContinuousLinearMap.pi fun x : T ↦ innerSL ℂ x.val
  have ht : TotallyBounded (G '' S) := by
    refine (isCompact_closedBall (0 : T → ℂ) (‖G‖ * B)).totallyBounded.subset ?_
    rintro _ ⟨u,hu,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (G.le_opNorm u).trans (mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg _))
  obtain ⟨Y,hY,hf,hcov⟩ := Metric.finite_approx_of_totallyBounded ht δ hδ
  have hs (y : Y) : ∃ v ∈ S, G v = y.val := hY y.property
  choose F hF he using hs
  let : Fintype Y := hf.fintype
  refine ⟨range F,finite_range _,?_⟩
  intro u hu
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem G hu))
  let z : Y := ⟨y,hy⟩
  refine mem_iUnion₂.mpr ⟨F z,mem_range_self z,?_⟩
  rw [Metric.mem_ball,dist_eq_norm]
  apply h u hu (F z) (hF z)
  intro x hx
  have hv : ‖G (u-F z)‖ < δ := by
    rw [map_sub,he]
    exact (dist_eq_norm (G u) y ▸ Metric.mem_ball.mp hd : ‖G u-y‖ < δ)
  exact (norm_le_pi_norm (G (u-F z)) (⟨x,hx⟩ : T)).trans hv.le

theorem compact_tests {S : Set H} {B : ℝ} (hb : ∀ u ∈ S, ‖u‖ ≤ B)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ S, ∀ v ∈ S, (∀ x ∈ K, ‖inner ℂ x (u-v)‖ ≤ δ) → ‖u-v‖ < ε) :
    TotallyBounded S := by
  apply finite_tests hb
  intro ε hε
  obtain ⟨K,hK,δ,hδ,h⟩ := hc ε hε
  have hs : Tendsto (fun r : ℝ ↦ r * (B+B)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (B+B)
  obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin.and
    (hs.eventually (gt_mem_nhds (show 0 < δ/2 by positivity)))).exists
  obtain ⟨T,_,ht,hcov⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded r hr
  refine ⟨T,ht,δ/2,by positivity,?_⟩
  intro u hu v hv he
  apply h u hu v hv
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_ball,dist_eq_norm] at hd
  have hd' := (norm_inner_le_norm (𝕜 := ℂ) (x-y) (u-v)).trans
    (mul_le_mul hd.le ((norm_sub_le u v).trans (add_le_add (hb u hu) (hb v hv)))
      (norm_nonneg _) (show 0 ≤ r from le_trans (norm_nonneg _) hd.le))
  calc
    _ = ‖inner ℂ (x-y) (u-v) + inner ℂ y (u-v)‖ := by rw [inner_sub_left,sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (hd'.trans hr'.le) (he y hy)).trans
      (by linarith))

end ANNS.CompactSobolev
