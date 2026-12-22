module

public import ANNS.ChapterIII.DescentMove

/-! # Local retractions for real analytic zero sets via III.2.57 -/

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


variable [FiniteDimensional ℝ E]

theorem retract_nonnegative (hf : AnalyticAt ℝ f a) (hp : ∀ z,0 ≤ f z) (ha : f a = 0)
    {A : Set E} (hA : ∀ᶠ x in 𝓝 a,x ∈ A ↔ f x = 0) : LocalRetraction A a := by
  obtain ⟨θ,ht,C,hc,h⟩ := GradientGraph.local_real hf ha
  have h' : ∀ᶠ x in 𝓝 a,f x ^ θ ≤ C * ‖fderiv ℝ f x‖ := by
    filter_upwards [h] with y hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp y)] using hy
  obtain ⟨K,L,hl,he⟩ := (hf.fderiv.contDiffAt (n:=1)).exists_lipschitzOnWith
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hl (inter_mem hf.eventually_analyticAt hA))
  let s := (2*(K:ℝ)+1)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hk : 2*(K:ℝ)*s ≤ 1 := by
    unfold s
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have d := local_control hp ha ht hc (convex_ball a r) (fun _ hx => (hi hx).2.1)
    (he.mono (fun _ hx => (hi hx).1)) hs hk
  have hb : ball a r ∈ 𝓝 a := ball_mem_nhds a hr
  have hw : move s f ⁻¹' ball a r ∈ 𝓝 a :=
    (move_cont s hf) (by rw [move_zero s hp ha];exact hb)
  apply d.retract (inter_mem (inter_mem hb hw) h')
  intro x hx
  rw [show x ∈ A ↔ f x = 0 from (hi hx.1.1).2.2]
  have ht' := sub_pos.mpr ht.2
  simp only [Function.comp_apply,budget]
  constructor
  · intro hz
    rw [hz,Real.zero_rpow ht'.ne',mul_zero]
  intro hz
  by_contra hz'
  have hy := lt_of_le_of_ne (hp x) (Ne.symm hz')
  exact (mul_pos (div_pos (by positivity) ht') (Real.rpow_pos_of_pos hy (1-θ))).ne' hz

theorem retract_analytic (hf : AnalyticAt ℝ f a) {A : Set E} (ha : a ∈ A)
    (hA : ∀ᶠ x in 𝓝 a,x ∈ A ↔ f x = 0) : LocalRetraction A a := by
  have hz := hA.self_of_nhds.mp ha
  refine retract_nonnegative (hf.pow 2) (fun z => sq_nonneg (f z)) (by simp [hz]) ?_
  filter_upwards [hA] with z h
  simp only [h,Pi.pow_apply,pow_eq_zero_iff (show (2:ℕ) ≠ 0 by decide)]

end ANNS.ChapterIII.Descent
