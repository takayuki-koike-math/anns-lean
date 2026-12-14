module

public import ANNS.ChapterI.GreeneWindowSolver

/-! # Continuous evaluation via shrinking integral tests and uniform boundedness
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure Y}
    {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [BarrelledSpace ℝ E]

omit [TopologicalSpace Y] in
theorem average_estimate {b f : Y → ℝ} {a ε : ℝ}
    (hb : Integrable b μ) (hf : Integrable (fun y ↦ f y * b y) μ)
    (hp : ∀ y,0 ≤ b y) (hi : 0 < ∫ y,b y ∂μ)
    (he : ∀ y ∈ support b,|f y - a| ≤ ε) :
    |(∫ y,b y ∂μ)⁻¹ * (∫ y,f y * b y ∂μ) - a| ≤ ε := by
  rw [← inv_mul_cancel_left₀ hi.ne' a,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hi),
    inv_mul_le_iff₀ hi,mul_comm (∫ y,b y ∂μ) ε,mul_comm (∫ y,b y ∂μ) a,← integral_const_mul,← integral_const_mul,
    ← integral_sub hf (hb.const_mul a),← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hb.const_mul ε) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (hp y)]
  by_cases hy : b y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_right (he y hy) (hp y)

theorem eval_of_integrals [FirstCountableTopology Y] (μ : Measure Y)
    (f : E → Y → ℝ) (x : Y) (hc : ∀ e,ContinuousAt (f e) x)
    (h : ∀ V ∈ 𝓝 x,∃ b : Y → ℝ,Integrable b μ ∧ (∀ y,0 ≤ b y) ∧
      0 < (∫ y,b y ∂μ) ∧ support b ⊆ V ∧
      (∀ e,Integrable (fun y ↦ f e y * b y) μ) ∧
      ∃ T : E →L[ℝ] ℝ,∀ e,T e = ∫ y,f e y * b y ∂μ) :
    ∃ T : E →L[ℝ] ℝ,∀ e,T e = f e x := by
  obtain ⟨V,hV⟩ := (𝓝 x).exists_antitone_basis
  choose b hi hp hm hs hf T ht using fun k ↦ h (V k) (hV.mem k)
  let g := fun k ↦ (∫ y,b k y ∂μ)⁻¹ • T k
  have H : Tendsto (fun k e ↦ g k e) atTop (𝓝 (fun e ↦ f e x)) := by
    rw [tendsto_pi_nhds]
    intro e
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k,hk⟩ := hV.mem_iff.mp ((hc e).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hε)))
    filter_upwards [eventually_ge_atTop k] with j hj
    simp only [g,smul_apply,smul_eq_mul,ht,Real.dist_eq]
    refine (average_estimate (hi j) (hf j e) (hp j) (hm j) (a := f e x) ?_).trans_lt
      (half_lt_self hε)
    intro y hy
    rw [← Real.dist_eq]
    exact (Metric.mem_ball.mp (hk (hV.antitone hj (hs j hy)))).le
  exact ⟨continuousLinearMapOfTendsto g H,fun _ ↦ rfl⟩

theorem derivative_of_evals {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : E → Z → ℝ) (x v : Z) (hd : ∀ e,DifferentiableAt ℝ (f e) x)
    (h : ∀ᶠ y in 𝓝 x,∃ L : E →L[ℝ] ℝ,∀ e,L e = f e y) :
    ∃ T : E →L[ℝ] ℝ,∀ e,T e = fderiv ℝ (f e) x v := by
  classical
  obtain ⟨V,hV,hx⟩ := eventually_iff_exists_mem.mp h
  have he (y : Z) : ∃ L : E →L[ℝ] ℝ,y ∈ V → ∀ e,L e = f e y := by
    by_cases hy : y ∈ V
    · obtain ⟨L,hL⟩ := hx y hy
      exact ⟨L,fun _ ↦ hL⟩
    · exact ⟨0,fun h' ↦ (hy h').elim⟩
  choose T ht using he
  let g : ℝ → E →L[ℝ] ℝ := fun t ↦ t⁻¹ • (T (x+t • v) - T x)
  have ha : HasDerivAt (fun t : ℝ ↦ x+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have H : Tendsto (fun t e ↦ g t e) (𝓝[≠] (0:ℝ)) (𝓝 (fun e ↦ fderiv ℝ (f e) x v)) := by
    rw [tendsto_pi_nhds]
    intro e
    have hb : HasFDerivAt (f e) (fderiv ℝ (f e) x) ((fun t : ℝ ↦ x+t • v) 0) := by
      simpa only [zero_smul,add_zero] using (hd e).hasFDerivAt
    have hr := (hb.comp_hasDerivAt 0 ha).tendsto_slope_zero
    simp only [Function.comp_apply,zero_add,zero_smul,add_zero] at hr
    have ha' : Tendsto (fun t : ℝ ↦ x+t • v) (𝓝[≠] 0) (𝓝 x) := by
      simpa using (ha.continuousAt.continuousWithinAt (s := {0}ᶜ)).tendsto
    apply hr.congr'
    filter_upwards [ha' hV] with t htv
    simp only [g,smul_apply,sub_apply,
      ht _ htv,ht x (mem_of_mem_nhds hV)]
  exact ⟨continuousLinearMapOfTendsto g H,fun _ ↦ rfl⟩

end ANNS.GreeneWu
