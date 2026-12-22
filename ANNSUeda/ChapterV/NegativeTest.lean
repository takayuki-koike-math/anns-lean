module

public import ANNSUeda.ChapterV.SurfaceGrowth
public import ANNS.ChapterIII.CircleTaylor
public import ANNS.ChapterIII.RealSubmean

/-! # ANNS V.4.6(ii). A negative Laplacian excludes an upper test, even for nonsmooth data. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


open scoped Laplacian
open ANNS.OneVariable Metric Real
open ANNS.ChapterIII.Plurisubharmonic.Plane

namespace Disc
variable {D : Set ℂ} {f g : ℂ → ℝ} {z : ℂ}

theorem negative_mean (hf : ContDiffAt ℝ 2 f z) (hn : Δ f z < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), CircleIntegrable f z r ∧ circleAverage f z r < f z := by
  have he : 0 < -(Δ f z)/8 := by linarith
  filter_upwards [approximation hf he,self_mem_nhdsWithin] with r h hr
  have hp : 0 < r := hr
  refine ⟨h.1,?_⟩
  have hl := (le_abs_self _).trans h.2
  nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hp) hn]

theorem no_contact (hD : D ∈ 𝓝 z) (hf : SubharmonicOn (ofReal f) D)
    (hg : ContDiffAt ℝ 2 g z) (hn : Δ g z < 0) (ha : 0 < a) :
    ¬ IsLocalMax (fun x => f x - a * g x) z := by
  intro h
  let c := f z - a * g z
  let v : ℂ → ℝ := (fun _ => c) + a • g
  have he : ∀ᶠ x in 𝓝 z,f x ≤ v x := by
    filter_upwards [h] with x hx
    exact sub_le_iff_le_add.mp hx
  have hc : ContinuousAt v z := continuousAt_const.add
    (continuousAt_const.smul hg.continuousAt)
  let b := v z - 1
  have hb : ∀ᶠ x in 𝓝 z,b < v x := hc.eventually (lt_mem_nhds (sub_one_lt _))
  obtain ⟨r,⟨hr,hi⟩,⟨hint,hlt⟩,hm⟩ :=
    ((small_discs (inter_mem hD (he.and hb))).and
      ((negative_mean hg hn).and (hf.clip_mean hD b))).exists
  have hsub := sphere_subset_closedBall.trans hi
  have hint' := clip_integrable hf.upper hr.le (hsub.trans inter_subset_left) b
  have hs : CircleIntegrable (a • g) z r := hint.smul a
  have hv : CircleIntegrable v z r := (circleIntegrable_const c z r).add hs
  have hle := circleAverage_mono hint' hv (by
    rw [abs_of_pos hr]
    intro x hx
    have hxy := (hsub hx).2
    rw [clip_coe (u := ofReal f) (a := f x) rfl]
    exact max_le hxy.2.le hxy.1)
  have hself : f z ≤ clip b (ofReal f) z := WithBot.coe_le_coe.mp (le_clip b (ofReal f) z)
  have hfinal := hself.trans (hm.trans hle)
  rw [show v = (fun _ => c) + a • g from rfl,
    circleAverage_add (circleIntegrable_const c z r) hs,circleAverage_const,
    circleAverage_smul,smul_eq_mul] at hfinal
  unfold c at hfinal
  linarith [mul_lt_mul_of_pos_left hlt ha]

end Disc

end
end ANNS.ChapterV
