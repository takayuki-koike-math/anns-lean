module

public import ANNS.ChapterI.HessianConvexity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! # ANNS Example I.4.8

The three asymptotically linear, increasing, locally strictly convex functions.
Strict convexity uses the local C2-perturbation definition in ANNS.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace ANNS.ConvexExamples

/-- The assertions of Example I.4.8, with smoothness and strict monotonicity included. -/
def Properties (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ f D ∧ StrictMonoOn f D ∧
    (∀ x ∈ D, Convexity.StrictlyConvexAt f x) ∧
    Tendsto (fun x => f x / x) atTop (𝓝 1)

theorem properties_of_derivatives {f : ℝ → ℝ} {D : Set ℝ}
    (hD : IsOpen D) (hc : Convex ℝ D) (hf : ContDiffOn ℝ ∞ f D)
    (hd : ∀ x ∈ D, 0 < deriv f x) (hdd : ∀ x ∈ D, 0 < deriv (deriv f) x)
    (ht : Tendsto (fun x => f x / x) atTop (𝓝 1)) : Properties f D := by
  refine ⟨hf, strictMonoOn_of_deriv_pos hc hf.continuousOn (fun x hx => hd x (interior_subset hx)),
    ?_, ht⟩
  intro x hx
  exact Convexity.strictlyConvexAt_of_deriv2_pos
    ((hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt (hD.mem_nhds hx)) (hdd x hx)

noncomputable def logOneAddExp (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

theorem contDiff_logOneAddExp : ContDiff ℝ ∞ logOneAddExp :=
  (contDiff_const.add Real.contDiff_exp).log (fun x => ne_of_gt (by positivity))

theorem deriv_logOneAddExp (x : ℝ) :
    deriv logOneAddExp x = Real.exp x / (1 + Real.exp x) := by
  change deriv (fun y : ℝ => Real.log (1 + Real.exp y)) x = _
  have hd := (((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)).log
    (by change 1 + Real.exp x ≠ 0; positivity)).deriv
  change deriv (fun y : ℝ => Real.log (1 + Real.exp y)) x = _ at hd
  simpa only [zero_add, Pi.add_apply] using hd

theorem deriv2_logOneAddExp (x : ℝ) :
    deriv (deriv logOneAddExp) x = Real.exp x / (1 + Real.exp x) ^ 2 := by
  rw [show deriv logOneAddExp = (fun y => Real.exp y / (1 + Real.exp y)) from funext deriv_logOneAddExp]
  have h := ((Real.hasDerivAt_exp x).div
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x))
      (by change 1 + Real.exp x ≠ 0; positivity)).deriv
  change deriv (fun y : ℝ => Real.exp y / (1 + Real.exp y)) x = _ at h
  rw [h]
  simp only [Pi.add_apply]
  ring

theorem logOneAddExp_eq (x : ℝ) :
    logOneAddExp x = x + Real.log (1 + Real.exp (-x)) := by
  have h : 1 + Real.exp x = Real.exp x * (1 + Real.exp (-x)) := by
    rw [mul_add, ← Real.exp_add]
    simp [add_comm]
  rw [logOneAddExp, h, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]

theorem tendsto_logOneAddExp_div : Tendsto (fun x => logOneAddExp x / x) atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hl : Tendsto (fun x : ℝ => Real.log (1 + Real.exp (-x))) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add he
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hh
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hl.div_atTop tendsto_id)
  apply (show Tendsto (fun x : ℝ => 1 + Real.log (1 + Real.exp (-x)) / x) atTop (𝓝 1) from
    by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [logOneAddExp_eq, add_div, div_self (ne_of_gt hx)]

noncomputable def exponentialPerturbation (a x : ℝ) : ℝ := x + Real.exp (-a * x)

theorem contDiff_exponentialPerturbation (a : ℝ) :
    ContDiff ℝ ∞ (exponentialPerturbation a) := by unfold exponentialPerturbation; fun_prop

theorem deriv_exponentialPerturbation (a x : ℝ) :
    deriv (exponentialPerturbation a) x = 1 - a * Real.exp (-a * x) := by
  have hd := ((hasDerivAt_id x).add (((hasDerivAt_id x).const_mul (-a)).exp)).deriv
  change deriv (exponentialPerturbation a) x = 1 + Real.exp (-a * x) * (-a * 1) at hd
  rw [hd]
  ring

theorem deriv2_exponentialPerturbation (a x : ℝ) :
    deriv (deriv (exponentialPerturbation a)) x = a ^ 2 * Real.exp (-a * x) := by
  rw [show deriv (exponentialPerturbation a) = (fun x => 1 - a * Real.exp (-a * x)) from
    funext (deriv_exponentialPerturbation a)]
  have hd := ((hasDerivAt_const x (1 : ℝ)).sub
    ((((hasDerivAt_id x).const_mul (-a)).exp).const_mul a)).deriv
  change deriv (fun y : ℝ => 1 - a * Real.exp (-a * y)) x =
    0 - a * (Real.exp (-a * x) * (-a * 1)) at hd
  rw [hd]
  ring

theorem deriv_exponentialPerturbation_pos {a x : ℝ} (ha : 0 < a)
    (hx : Real.log a / a < x) : 0 < deriv (exponentialPerturbation a) x := by
  rw [deriv_exponentialPerturbation]
  have hlt : -a * x < -Real.log a := by have := (div_lt_iff₀ ha).mp hx; nlinarith
  have he : Real.exp (-a * x) < a⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr ha), Real.log_inv]
    exact Real.exp_lt_exp.mpr hlt
  have hh := mul_lt_mul_of_pos_left he ha
  rw [mul_inv_cancel₀ (ne_of_gt ha)] at hh
  linarith

theorem tendsto_exponentialPerturbation_div {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => exponentialPerturbation a x / x) atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    convert tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop ha (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)) using 1
    ext x
    simp only [Function.comp_apply, id_eq, neg_mul]
  have ht : Tendsto (fun x : ℝ => 1 + Real.exp (-a * x) / x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (he.div_atTop tendsto_id)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [exponentialPerturbation, add_div, ne_of_gt hx]

noncomputable def powerPerturbation (b x : ℝ) : ℝ := x - x ^ b

theorem contDiffAt_powerPerturbation (b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (powerPerturbation b) x :=
  contDiffAt_id.sub (Real.contDiffAt_rpow_const_of_ne hx)

theorem deriv_powerPerturbation (b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (powerPerturbation b) x = 1 - b * x ^ (b - 1) := by
  exact ((hasDerivAt_id x).sub (Real.hasDerivAt_rpow_const (Or.inl hx))).deriv

theorem deriv2_powerPerturbation (b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv (powerPerturbation b)) x = b * (1 - b) * x ^ (b - 2) := by
  have he : deriv (powerPerturbation b) =ᶠ[𝓝 x] (fun y => 1 - b * y ^ (b - 1)) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact deriv_powerPerturbation b hy
  rw [he.deriv_eq]
  have hd := ((hasDerivAt_const x (1 : ℝ)).sub
    ((Real.hasDerivAt_rpow_const (p := b - 1) (Or.inl hx)).const_mul b)).deriv
  change deriv (fun y : ℝ => 1 - b * y ^ (b - 1)) x =
    0 - b * ((b - 1) * x ^ (b - 1 - 1)) at hd
  rw [hd, show b - 1 - 1 = b - 2 by ring]
  ring

theorem deriv_powerPerturbation_pos {b x : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hx : b ^ (1 / (1 - b)) < x) : 0 < deriv (powerPerturbation b) x := by
  have hxpos : 0 < x := (Real.rpow_pos_of_pos hb _).trans hx
  rw [deriv_powerPerturbation b (ne_of_gt hxpos)]
  have hbase : b < x ^ (1 - b) := by
    have hh := Real.rpow_lt_rpow (Real.rpow_nonneg hb.le _) hx (by linarith : 0 < 1 - b)
    simpa [one_div, Real.rpow_inv_rpow hb.le (by linarith : 1 - b ≠ 0)] using hh
  have hp : x ^ (b - 1) = (x ^ (1 - b))⁻¹ := by
    rw [show b - 1 = -(1 - b) by ring, Real.rpow_neg hxpos.le]
  rw [hp]
  have hlt : b * (x ^ (1 - b))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hxpos _)]
    exact hbase
  linarith

theorem tendsto_powerPerturbation_div {b : ℝ} (hb : b < 1) :
    Tendsto (fun x => powerPerturbation b x / x) atTop (𝓝 1) := by
  have hp : Tendsto (fun x : ℝ => x ^ (b - 1)) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < 1 - b)
  have ht : Tendsto (fun x : ℝ => 1 - x ^ (b - 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hp
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [powerPerturbation, sub_div, ne_of_gt hx, Real.rpow_sub hx]

end ANNS.ConvexExamples

namespace ANNS.ChapterI

/-- The example in Remark I.4.6: ordinary strict convexity does not imply ANNS strict convexity. -/
theorem remark_4_6 : StrictConvexOn ℝ univ (fun x : ℝ => x ^ 4) ∧
    ¬ Convexity.StrictlyConvexAt (fun x : ℝ => x ^ 4) 0 := by
  refine ⟨(show Even (4 : ℕ) by norm_num).strictConvexOn_pow (by norm_num), ?_⟩
  intro hs
  have hf : ContDiffAt ℝ 2 (fun x : ℝ => x ^ 4) 0 := by fun_prop
  have hd : deriv (fun x : ℝ => x ^ 4) = (fun x => 4 * x ^ 3) := by
    funext x
    simp
  have hdd : deriv (deriv (fun x : ℝ => x ^ 4)) 0 = 0 := by
    rw [hd]
    simp
  have hh := Convexity.positive_hessian_of_strictlyConvexAt hf hs (1 : ℝ) one_ne_zero
  rw [Convexity.hessian_real_apply hf, hdd] at hh
  norm_num at hh

theorem example_4_8_i : ConvexExamples.Properties ConvexExamples.logOneAddExp univ := by
  apply ConvexExamples.properties_of_derivatives isOpen_univ convex_univ
    ConvexExamples.contDiff_logOneAddExp.contDiffOn
  · intro x _
    rw [ConvexExamples.deriv_logOneAddExp]
    positivity
  · intro x _
    rw [ConvexExamples.deriv2_logOneAddExp]
    positivity
  · exact ConvexExamples.tendsto_logOneAddExp_div

theorem example_4_8_ii {a : ℝ} (ha : 0 < a) :
    ConvexExamples.Properties (ConvexExamples.exponentialPerturbation a) (Ioi (Real.log a / a)) := by
  apply ConvexExamples.properties_of_derivatives isOpen_Ioi (convex_Ioi _)
    (ConvexExamples.contDiff_exponentialPerturbation a).contDiffOn
  · exact fun _ hx => ConvexExamples.deriv_exponentialPerturbation_pos ha hx
  · intro x _
    rw [ConvexExamples.deriv2_exponentialPerturbation]
    exact mul_pos (sq_pos_of_pos ha) (Real.exp_pos _)
  · exact ConvexExamples.tendsto_exponentialPerturbation_div ha

theorem example_4_8_iii {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ConvexExamples.Properties (ConvexExamples.powerPerturbation b) (Ioi (b ^ (1 / (1 - b)))) := by
  have hxpos (x : ℝ) (hx : x ∈ Ioi (b ^ (1 / (1 - b)))) : 0 < x :=
    (Real.rpow_pos_of_pos hb _).trans hx
  apply ConvexExamples.properties_of_derivatives isOpen_Ioi (convex_Ioi _)
  · exact fun x hx => (ConvexExamples.contDiffAt_powerPerturbation b (ne_of_gt (hxpos x hx))).contDiffWithinAt
  · exact fun _ hx => ConvexExamples.deriv_powerPerturbation_pos hb hb1 hx
  · intro x hx
    rw [ConvexExamples.deriv2_powerPerturbation b (ne_of_gt (hxpos x hx))]
    exact mul_pos (mul_pos hb (by linarith)) (Real.rpow_pos_of_pos (hxpos x hx) _)
  · exact ConvexExamples.tendsto_powerPerturbation_div hb1

end ANNS.ChapterI
