module

public import ANNS.ChapterIII.DescentQuadratic
public import ANNS.ChapterIII.DescentBudget

/-! # A Łojasiewicz inequality gives the descent conditions -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.Descent

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {a x y : E} {s : ℝ} {V : Set E} {K : ℝ≥0}

theorem move_cont (s : ℝ) (hf : AnalyticAt ℝ f x) : ContinuousAt (move s f) x := by
  have hg : ContinuousAt (gradient f) x :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp hf.fderiv.continuousAt
  exact continuousAt_id.sub (continuousAt_const.smul hg)

theorem move_zero (s : ℝ) (hp : ∀ z,0 ≤ f z) (hx : f x = 0) :
    move s f x = x := by
  have h : IsLocalMin f x := Eventually.of_forall fun z => hx.le.trans (hp z)
  simp only [move,gradient,h.fderiv_eq_zero,map_zero,smul_zero,sub_zero]

theorem move_fixed (hs : 0 < s) (hp : ∀ z,0 ≤ f z) {θ C : ℝ}
    (h : f x ^ θ ≤ C * ‖fderiv ℝ f x‖) :
    move s f x = x ↔ f x = 0 := by
  refine ⟨?_,move_zero s hp⟩
  intro hx
  have hh := move_dist hs f x
  rw [hx,dist_self,eq_comm,mul_eq_zero] at hh
  rw [hh.resolve_left hs.ne',mul_zero] at h
  exact le_antisymm (le_of_not_gt (fun he => (Real.rpow_pos_of_pos he θ).not_ge h)) (hp _)

theorem local_control (hp : ∀ z,0 ≤ f z) (ha : f a = 0)
    {θ C : ℝ} (ht : θ ∈ Ioo (0 : ℝ) 1) (hc : 0 < C)
    (hv : Convex ℝ V) (hd : ∀ z ∈ V,AnalyticAt ℝ f z)
    (hl : LipschitzOnWith K (fderiv ℝ f) V) (hs : 0 < s) (hk : 2*(K:ℝ)*s ≤ 1) :
    Control a (V ∩ move s f ⁻¹' V ∩ {x | f x ^ θ ≤ C * ‖fderiv ℝ f x‖})
      (budget θ C ∘ f) (move s f) := by
  have hθ := sub_pos.mpr ht.2
  have hz (x : E) : (budget θ C ∘ f) x = 0 ↔ f x = 0 := by
    simp only [Function.comp_apply,budget]
    constructor
    · intro hx
      by_contra he
      have hy := lt_of_le_of_ne (hp x) (Ne.symm he)
      exact (mul_pos (div_pos (by positivity) hθ) (Real.rpow_pos_of_pos hy (1-θ))).ne' hx
    intro he
    rw [he,Real.zero_rpow hθ.ne',mul_zero]
  refine ⟨(hz a).mpr ha,?_,fun _ hx => move_cont _ (hd _ hx.1.1),?_,?_,?_⟩
  · intro x hx
    exact continuousAt_const.mul ((Real.continuous_rpow_const hθ.le).continuousAt.comp
      (hd x hx.1.1).continuousAt)
  · intro x
    exact mul_nonneg (div_nonneg (by positivity) hθ.le) (Real.rpow_nonneg (hp _) _)
  · intro x hx
    rcases eq_or_lt_of_le (hp x) with he|he
    · rw [move_zero _ hp he.symm,dist_self,zero_add]
    exact travel ht hc (hp _) he dist_nonneg (norm_nonneg _) hx.2
      (descent hv (fun _ hz => (hd _ hz).differentiableAt) hl hs hk hx.1.1 hx.1.2)
  intro x hx
  exact (move_fixed hs hp (θ:=θ) (C:=C) hx.2).trans (hz x).symm

end ANNS.ChapterIII.Descent
