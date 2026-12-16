module

public import Oka.Bounded

@[expose] public section
/-! Division by the last coordinate after subtracting the constant term.
A circle integral proves joint analyticity across the hyperplane y = 0. -/

noncomputable section
open Set Filter Metric Polynomial
open scoped Topology ContDiff
namespace Oka.Preparation
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open Complex Oka.Cauchy
def cylinder (V : Type) [NormedAddCommGroup V] (R r : ℝ) : Set (V × ℂ) :=
  ball 0 R ×ˢ ball 0 r

def ySlope (f : V × ℂ → ℂ) (z : V × ℂ) : ℂ :=
  dslope (fun y => f (z.1, y)) 0 z.2

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem y_mul_ySlope (f : V × ℂ → ℂ) (z : V × ℂ) :
    z.2 * ySlope f z = f z - f (z.1, 0) := by
  simpa only [ySlope, sub_zero, smul_eq_mul] using
    sub_smul_dslope (fun y => f (z.1, y)) 0 z.2

/-- The divided difference in the fibre is analytic jointly, including along y = 0.
Use the Cauchy formula for the one-variable divided difference. Its boundary values
are an analytic family in the base variables, with a compact circle parameter. -/
theorem analyticOnNhd_ySlope_inner [FiniteDimensional ℂ V]
    {U : Set V} (hU : IsOpen U) {r : ℝ} (hr : 0 < r)
    (F : V × ℂ → ℂ) (hF : AnalyticOnNhd ℂ F (U ×ˢ closedBall 0 r)) :
    AnalyticOnNhd ℂ (ySlope F) (U ×ˢ ball 0 r) := by
  let S := sphere (0 : ℂ) r
  let a : C(S, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hn (t : S) : a t ≠ 0 := sphere_ne (mem_ball_self hr) t
  have hm (x : V) (hx : x ∈ U) (t : S) : (x, a t) ∈ U ×ˢ closedBall (0 : ℂ) r :=
    ⟨hx, sphere_subset_closedBall t.property⟩
  have hm0 (x : V) (hx : x ∈ U) : (x, (0 : ℂ)) ∈ U ×ˢ closedBall (0 : ℂ) r :=
    ⟨hx, mem_closedBall_self hr.le⟩
  let b : V → S → ℂ := fun x t => (F (x, a t) - F (x, 0)) / a t
  have hb : ContinuousOn (fun p : V × S => b p.1 p.2) (U ×ˢ univ) :=
    by
      have h₁ : ContinuousOn (fun p : V × S => F (p.1, a p.2)) (U ×ˢ univ) :=
        hF.continuousOn.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd)).continuousOn
          (fun p hp => hm _ hp.1 _)
      have h₂ : ContinuousOn (fun p : V × S => F (p.1, 0)) (U ×ˢ univ) :=
        hF.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
          (fun p hp => hm0 _ hp.1)
      exact (h₁.sub h₂).div (a.continuous.comp continuous_snd).continuousOn (fun p _ => hn p.2)
  have hd (t : S) : DifferentiableOn ℂ (fun x => b x t) U := by
    have h₁ : AnalyticOnNhd ℂ (fun x => F (x, a t)) U :=
      hF.comp (analyticOnNhd_id.prod analyticOnNhd_const) (fun _ hx => hm _ hx t)
    have h₂ : AnalyticOnNhd ℂ (fun x => F (x, 0)) U :=
      hF.comp (analyticOnNhd_id.prod analyticOnNhd_const) (fun _ hx => hm0 _ hx)
    exact fun x hx => (((h₁ x hx).sub (h₂ x hx)).div analyticAt_const (hn t)).differentiableAt.differentiableWithinAt
  obtain ⟨g, hg, he⟩ := Families.lift (families V) hU b hb hd
  let k := 2 * (Real.pi : ℂ) * I
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero, I_ne_zero]
  let L := circleFunctional 0 r hr.le
  let G := fun z : V × ℂ => k⁻¹ * L (Ring.inverse (a - z.2 • 1) * g z.1)
  have ha : AnalyticOnNhd ℂ G (U ×ˢ ball 0 r) := by
    intro z hz
    have hx : ∀ t, a t ≠ z.2 := fun t => sphere_ne hz.2 t
    exact (show AnalyticAt ℂ (fun _ : V × ℂ => k⁻¹) z from analyticAt_const).mul
      ((L.analyticAt _).comp_of_eq (((kernel_analytic a z.2 hx).comp_of_eq analyticAt_snd rfl).mul
        ((hg z.1 hz.1).comp_of_eq analyticAt_fst rfl)) rfl)
  apply ha.congr (hU.prod isOpen_ball)
  intro z hz
  let f := fun y => F (z.1, y)
  have hy : AnalyticOnNhd ℂ f (closedBall 0 r) :=
    hF.comp (analyticOnNhd_const.prod analyticOnNhd_id) (fun _ ht => ⟨hz.1, ht⟩)
  have hs : AnalyticOnNhd ℂ (dslope f 0) (closedBall 0 r) := fun t ht => (hy t ht).dslope 0
  have hc := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (f := dslope f 0) countable_empty hz.2 hs.continuousOn
    (fun t ht => (hs t (ball_subset_closedBall ht.1)).differentiableAt)
  symm
  change dslope f 0 z.2 = k⁻¹ * circleFunctional 0 r hr.le (Ring.inverse (a - z.2 • 1) * g z.1)
  rw [circleFunctional_eq _ _ _ _ (fun y => (y - z.2)⁻¹ • dslope f 0 y) (by
    intro y hy'
    have hny : y ≠ 0 := hn ⟨y, hy'⟩
    rw [ContinuousMap.mul_apply, kernelInverse_apply _ _ (fun t => sphere_ne hz.2 t),
      he z.1 hz.1]
    simp [a, b, f, dslope_of_ne _ hny, slope_def_field]), hc]
  change _ = k⁻¹ * (k * dslope f 0 z.2)
  rw [inv_mul_cancel_left₀ hk]

theorem analyticOnNhd_ySlope [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) (F : V × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (cylinder V R r)) :
    AnalyticOnNhd ℂ (ySlope F) (cylinder V R r) := by
  have hinner : AnalyticOnNhd ℂ (ySlope F) (cylinder V R (r / 2)) :=
    analyticOnNhd_ySlope_inner isOpen_ball (half_pos hr) F
      (hF.mono (fun z hz => ⟨hz.1, (closedBall_subset_ball (by linarith : r / 2 < r)) hz.2⟩))
  intro z hz
  by_cases hy : z.2 = 0
  · exact hinner z ⟨hz.1, by simpa [hy] using (mem_ball_self (x := (0 : ℂ)) (half_pos hr))⟩
  have hzero : AnalyticAt ℂ (fun w : V × ℂ => F (w.1, 0)) z :=
    (hF (z.1, 0) ⟨hz.1, mem_ball_self hr⟩).comp_of_eq
      (show AnalyticAt ℂ (fun w : V × ℂ => (w.1, (0 : ℂ))) z from
        analyticAt_fst.prod analyticAt_const) rfl
  have hd := ((hF z hz).sub hzero).div analyticAt_snd hy
  apply hd.congr
  filter_upwards [continuous_snd.continuousAt.eventually_ne hy] with w hw
  simp [ySlope, dslope_of_ne _ hw, slope_def_field]

theorem dslope_congr_at_zero {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g)
    {y : ℂ} (hy : f y = g y) : dslope f 0 y = dslope g 0 y := by
  by_cases hz : y = 0
  · subst y
    simpa only [dslope_same] using h.deriv_eq
  · simp only [dslope_of_ne _ hz, slope_def_field, hy, h.self_of_nhds]

theorem dslope_add (f g : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0)
    (hg : DifferentiableAt ℂ g 0) (y : ℂ) :
    dslope (f + g) 0 y = dslope f 0 y + dslope g 0 y := by
  by_cases hz : y = 0
  · subst y
    simpa only [dslope_same] using (hf.hasDerivAt.add hg.hasDerivAt).deriv
  · simp only [dslope_of_ne _ hz, slope_def_field, Pi.add_apply]
    ring

theorem dslope_smul (c : ℂ) (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0) (y : ℂ) :
    dslope (c • f) 0 y = c • dslope f 0 y := by
  by_cases hz : y = 0
  · subst y
    simpa only [dslope_same] using (hf.hasDerivAt.const_smul c).deriv
  · simp only [dslope_of_ne _ hz, slope_def_field, Pi.smul_apply, smul_eq_mul]
    ring

theorem dslope_mul_coordinate (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f 0) (y : ℂ) :
    dslope (fun t => t * f t) 0 y = f y := by
  by_cases hz : y = 0
  · subst y
    simpa only [dslope_same, Pi.mul_def, id_eq, one_mul, zero_mul, add_zero] using
      ((hasDerivAt_id (0 : ℂ)).mul hf.hasDerivAt).deriv
  · simp [dslope_of_ne _ hz, slope_def_field, hz]

omit [NormedSpace ℂ V] in
theorem ySlope_congr {R r : ℝ} (hr : 0 < r) {f g : V × ℂ → ℂ}
    (he : EqOn f g (cylinder V R r)) :
    EqOn (ySlope f) (ySlope g) (cylinder V R r) := by
  intro z hz
  apply dslope_congr_at_zero ?_ (he hz)
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with y hy
  exact he ⟨hz.1, hy⟩

omit [NormedSpace ℂ V] in
theorem iterate_ySlope_congr {R r : ℝ} (hr : 0 < r) {f g : V × ℂ → ℂ}
    (he : EqOn f g (cylinder V R r)) (n : ℕ) :
    EqOn (ySlope^[n] f) (ySlope^[n] g) (cylinder V R r) := by
  induction n with
  | zero => exact he
  | succ n ih => simpa only [Function.iterate_succ_apply'] using ySlope_congr hr ih

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem iterate_ySlope_slice (n : ℕ) (f : V × ℂ → ℂ) (x : V) :
    (fun y => (ySlope^[n] f) (x, y)) = (Function.swap dslope (0 : ℂ))^[n] (fun y => f (x, y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    simp only [Function.iterate_succ_apply', ySlope, Function.swap]
    rw [ih]

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem finite_taylor_identity (f : V × ℂ → ℂ) (n : ℕ) (z : V × ℂ) :
    f z = (∑ i ∈ Finset.range n, (ySlope^[i] f) (z.1, 0) * z.2 ^ i) +
      z.2 ^ n * (ySlope^[n] f) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := y_mul_ySlope (ySlope^[n] f) z
    rw [← Function.iterate_succ_apply' ySlope n f] at he
    rw [Finset.sum_range_succ, ih]
    rw [pow_succ]
    linear_combination -z.2 ^ n * he

theorem analyticOnNhd_iterate_ySlope [FiniteDimensional ℂ V]
    {R r : ℝ} (hr : 0 < r) {f : V × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (cylinder V R r)) (n : ℕ) :
    AnalyticOnNhd ℂ (ySlope^[n] f) (cylinder V R r) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using analyticOnNhd_ySlope hr _ ih

end Oka.Preparation
