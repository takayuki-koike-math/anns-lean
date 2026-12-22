module

public import ANNS.ChapterIII.UedaTangentialJet
public import ANNS.ChapterIII.UedaSmoothFactor

/-! # ANNS V.4.6. The corrected plane model and its normalized growth -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2170000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {m k : ℕ} {p y : ℂ × ℂ} {f g : ℂ × ℂ → ℂ} {χ : ℂ × ℂ → ℝ} {t ε : ℝ}

namespace Plane

variable {s : ℂ × ℂ → ℝ}

/-- A local expression for the common global functions. -/
structure Model (m : ℕ) (p : ℂ × ℂ) (g : ℂ × ℂ → ℂ) (s χ : ℂ × ℂ → ℝ) : Prop where
  on_axis : p.2 = 0
  smooth : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y
  cut : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ χ y
  formula : ∀ᶠ y in 𝓝 p, y.2 ≠ 0 → s y = modulus (pole m g) y
  order : TangentOrder p (m+1) g

namespace Model

theorem limits (h : Model m p g s χ) (hm : 0 < m) :
    PoleLimits (puncture p) p (pole m g) (N m) T (D g p T) (D (co g) p T) :=
  Plane.limits hm h.on_axis (h.smooth.self_of_nhds.of_le (by simp)) h.order

theorem normalized (h : Model m p g s χ) (hm : 0 < m) (t ε : ℝ) :
    ∀ᶠ y in 𝓝 p,
      ContDiffAt ℝ ∞ (factor m g χ t ε) y ∧ 0 < factor m g χ t ε y ∧
      (y.2 = 0 → factor m g χ t ε y = 1) ∧
      (y.2 ≠ 0 → perturbed s χ t ε y = ‖y.2‖ ^ (-(2*(m:ℝ)*t)) * factor m g χ t ε y) := by
  have nn : numerator m g p ≠ 0 := by rw [center hm h.on_axis]; exact one_ne_zero
  have hg := h.smooth.self_of_nhds
  have hf := factor_smooth m hg h.cut.self_of_nhds nn t ε
  have hp : 0 < factor m g χ t ε p := by rw [factor_one hm h.on_axis]; exact zero_lt_one
  filter_upwards [h.smooth,h.cut,h.formula,(num_cont m hg.continuousAt).eventually_ne nn,
    hf.continuousAt.eventually (lt_mem_nhds hp)] with y dy cy ey ny py
  refine ⟨factor_smooth m dy cy ny t ε,py,fun hy => factor_one hm hy g χ t ε,fun hy => ?_⟩
  rw [← factor_formula m hy ny χ,perturbed,perturbed,ey hy]

theorem local_formula (h : Model m p g s χ) (t ε : ℝ) :
    ∀ᶠ y in puncture p,
      perturbed s χ t ε =ᶠ[𝓝 y] perturbed (modulus (pole m g)) χ t ε := by
  filter_upwards [h.formula.eventually_nhds.filter_mono (near p),off p] with y he hy
  filter_upwards [he,continuousAt_snd.eventually_ne hy] with z hz hn
  rw [perturbed,perturbed,hz hn]

theorem regular (h : Model m p g s χ) (hm : 0 < m) (t ε : ℝ) :
    ∀ᶠ y in puncture p, ContDiffAt ℝ ∞ (perturbed s χ t ε) y := by
  filter_upwards [h.local_formula t ε,(h.limits hm).nonzero,h.smooth.filter_mono (near p),
    h.cut.filter_mono (near p),off p] with y he hn hg hc hy
  have hd : ContDiffAt ℝ ∞ (pole m g) y := ((main_smooth m hy).restrict_scalars ℝ).add hg
  exact (perturbed_smooth (smooth_modulus hd) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    hc t ε).congr_of_eventuallyEq he

theorem entries (h : Model m p g s χ) (t ε : ℝ) :
    ∀ᶠ y in puncture p, ∀ u v, levi (rc (perturbed s χ t ε)) y u v =
      levi (rc (perturbed (modulus (pole m g)) χ t ε)) y u v := by
  filter_upwards [h.local_formula t ε] with y he u v
  exact levi_congr (he.mono fun _ hz => congrArg Complex.ofReal hz) u v

end Model

end Plane

end ANNS.ChapterIII.UedaLevi
