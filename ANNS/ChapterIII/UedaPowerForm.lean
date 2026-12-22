module

public import ANNS.ChapterIII.UedaRealPower

/-! # ANNS V.4.6. The scaled Levi form of a real power -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {s χ : E → ℝ} {t ε : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem pw_sub (s : E → ℝ) (x : E) (t : ℝ) (h : s x ≠ 0) :
    pw s (t-1) x = pw s t x / rc s x := by
  rw [pw,Real.rpow_sub_one h,Complex.ofReal_div]
  rfl

theorem d_scale (c : ℂ) (hf : DifferentiableAt ℝ f x) (u : E) :
    D (fun y => c * f y) x u = c * D f x u := by
  rw [D_mul (differentiableAt_const c) hf,d_const,zero_mul,zero_add]

def primary (s : E → ℝ) (t : ℝ) (x u v : E) : ℂ :=
  levi (rc s) x u v + ((t:ℂ)-1) * (D (rc s) x u * Db (rc s) x v / rc s x)

theorem levi_pw (h : ContDiffAt ℝ 2 s x) (hx : s x ≠ 0) (t : ℝ) (u v : E) :
    levi (pw s t) x u v = (t:ℂ) * pw s (t-1) x * primary s t x u v := by
  have e : (fun y => Db (pw s t) y v) =ᶠ[𝓝 x]
      fun y => ((t:ℂ) * pw s (t-1) y) * Db (rc s) y v := by
    filter_upwards [h.eventually (by simp),h.continuousAt.eventually_ne hx] with y hy hn
    exact db_power (hy.differentiableAt (by norm_num)) hn t v
  have hs := h.differentiableAt (by norm_num)
  have hg := pw_diff hs hx (t-1)
  have hp : DifferentiableAt ℝ (fun y => (t:ℂ) * pw s (t-1) y) x :=
    (differentiableAt_const _).mul hg
  unfold primary levi
  rw [D_congr e u,D_mul hp (db_diff (rc_smooth h) v),d_scale _ hg,
    d_power hs hx (t-1),pw_sub s x (t-1) hx,Complex.ofReal_sub,Complex.ofReal_one]
  ring

def perturbed (s χ : E → ℝ) (t ε : ℝ) (x : E) : ℝ :=
  s x ^ t + ε * (χ x * s x ^ (t-1))

theorem perturbed_smooth {k : WithTop ℕ∞} (hs : ContDiffAt ℝ k s x) (hx : s x ≠ 0)
    (hc : ContDiffAt ℝ k χ x) (t ε : ℝ) :
    ContDiffAt ℝ k (perturbed s χ t ε) x :=
  (hs.rpow contDiffAt_const hx).add
    (contDiffAt_const.mul (hc.mul (hs.rpow contDiffAt_const hx)))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem rc_perturbed (s χ : E → ℝ) (t ε : ℝ) :
    rc (perturbed s χ t ε) =
      fun y => pw s t y + (ε:ℂ) * (rc χ y * pw s (t-1) y) := by
  funext y
  simp only [rc,perturbed,pw,Complex.ofReal_add,Complex.ofReal_mul]

end ANNS.ChapterIII.UedaLevi
