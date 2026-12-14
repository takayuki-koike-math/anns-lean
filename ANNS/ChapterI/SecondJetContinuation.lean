module

public import ANNS.ChapterI.JetContinuation
public import ANNS.ChapterI.AronszajnBall

/-! # I.8.65. Uniqueness from full Hessian control, in arbitrary finite dimension. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.UniqueContinuation

open Filter Topology Metric
open scoped ContDiff
variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E]
def jet (f : E → F) (x : E) := (f x,fderiv ℝ f x)

omit [FiniteDimensional ℝ E] in
theorem jet_bound {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ (fderiv ℝ f) x)
    {C : ℝ} (hc : 0 ≤ C) (hb : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C*(‖f x‖+‖fderiv ℝ f x‖)) :
    ‖fderiv ℝ (jet f) x‖ ≤ (1+2*C)*‖jet f x‖ := by
  have ha : ‖f x‖ ≤ ‖jet f x‖ := le_max_left _ _
  have hd : ‖fderiv ℝ f x‖ ≤ ‖jet f x‖ := le_max_right _ _
  have h1 : ‖fderiv ℝ f x‖ ≤ (1+2*C)*‖jet f x‖ := by nlinarith [norm_nonneg (jet f x)]
  have h2 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (1+2*C)*‖jet f x‖ :=
    hb.trans (by nlinarith [norm_nonneg (jet f x)])
  unfold jet
  rw [(hf.hasFDerivAt.prodMk hf'.hasFDerivAt).fderiv]
  refine ((fderiv ℝ f x).prod (fderiv ℝ (fderiv ℝ f) x)).opNorm_le_bound (by positivity) ?_
  intro v
  rw [ContinuousLinearMap.prod_apply,Prod.norm_def]
  exact max_le (((fderiv ℝ f x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
    (((fderiv ℝ (fderiv ℝ f) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))

theorem second_order {U : Set E} {f : E → F} (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hb : ∀ x ∈ U,∃ C : ℝ,0 ≤ C ∧ ∀ᶠ y in 𝓝 x,
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C*(‖f y‖+‖fderiv ℝ f y‖))
    {x : E} (hx : x ∈ U) (he : f =ᶠ[𝓝 x] 0) : EqOn f 0 U := by
  have hd (z) (hz : z ∈ U) := (hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hd' (z) (hz : z ∈ U) := ((hf.fderiv_of_isOpen (m:=∞) ho (by simp)).contDiffAt
    (ho.mem_nhds hz)).differentiableAt (by simp)
  have hj : jet f x=0 := by
    exact Prod.ext he.eq_of_nhds (by change fderiv ℝ f x=0; rw [he.fderiv_eq]; simp)
  have hl (z) (hz : z ∈ U) : ∃ K : ℝ,0 < K ∧ ∀ᶠ y in 𝓝 z,
      ‖fderiv ℝ (jet f) y‖ ≤ K*‖jet f y‖ := by
    obtain ⟨C,hC,hb'⟩ := hb z hz
    refine ⟨1+2*C,by positivity,?_⟩
    filter_upwards [ho.mem_nhds hz,hb'] with y hy he'
    exact jet_bound (hd _ hy) (hd' _ hy) hC he'
  intro y hy
  exact congrArg Prod.fst (first_order ho hc (fun z hz ↦ (hd z hz).prodMk (hd' z hz)) hl hx hj hy)

end ANNS.UniqueContinuation
