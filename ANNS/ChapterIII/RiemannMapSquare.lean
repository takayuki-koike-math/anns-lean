module

public import ANNS.ChapterIII.RiemannMapStrict

/-! # ANNS III.2.176. Analyticity of the square-root lift on the source. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

theorem sqrt_diff (he : ∀ x, g x ^ 2 = f x) (hf : DifferentiableAt ℂ f z)
    (hg : ContinuousAt g z) (hz : f z ≠ 0) :
    DifferentiableAt ℂ g z := by
  have hz' : g z ≠ 0 := by intro h; apply hz; rw [← he z,h]; norm_num
  have hp : g z + g z ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hz'
  have hu := hg.tendsto.mono_left (nhdsWithin_le_nhds (s:={z}ᶜ))
  have hl := (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).div (hu.add_const (g z)) hp
  suffices HasDerivAt g (deriv f z / (g z + g z)) z from this.differentiableAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hl.congr'
  filter_upwards [(hu.add_const (g z)).eventually (isOpen_ne_fun
    continuous_id continuous_const |>.mem_nhds hp)] with x hx
  change g x + g z ≠ 0 at hx
  change slope f z x / (g x + g z) = slope g z x
  rw [slope_def_field,slope_def_field,← he,← he,
    sq_sub_sq,div_right_comm,mul_div_cancel_left₀ _ hx]

theorem univalent_root (ho : IsOpen U) (hs : IsSimplyConnected U)
    (hf : AnalyticOnNhd ℂ f U) (hi : InjOn f U)
    (h₀ : 0 ∉ f '' U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ InjOn g U ∧ ∀ x,g x ^ 2 = f x := by
  obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_pow_eq hs ho hf.continuousOn h₀ two_ne_zero
  have hd : DifferentiableOn ℂ g U := fun x hx =>
    (sqrt_diff he (hf x hx).differentiableAt (hg.continuousAt (ho.mem_nhds hx))
      (fun h => h₀ ⟨x,hx,h⟩)).differentiableWithinAt
  refine ⟨g,hd.analyticOnNhd ho,fun x hx y hy e => hi hx hy ?_,he⟩
  rw [← he,← he,e]

theorem square_root (ho : IsOpen U) (hs : IsSimplyConnected U)
    (hf : AnalyticOnNhd ℂ f U) (hi : InjOn f U) (hm : MapsTo f U unit)
    (h₀ : 0 ∉ f '' U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ MapsTo g U unit ∧ InjOn g U ∧ ∀ x,g x ^ 2 = f x := by
  obtain ⟨g,hg,hi',he⟩ := univalent_root ho hs hf hi h₀
  refine ⟨g,hg,fun x hx => ?_,hi',he⟩
  have ht := inside.mp (hm hx)
  rw [← he,norm_pow] at ht
  exact inside.mpr (by nlinarith)

end ANNS.ChapterIII.Uniformization
