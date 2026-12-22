module

public import ANNS.ChapterIII.WeierstrassPlaneOrigin

/-! # ANNS v1.2 p.516. The second derivative of the Weierstrass function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open Filter Set
open scoped Topology PeriodPair
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

variable (L : PeriodPair) {x y z : ℂ}

theorem vanish_at_origin {f : ℂ → ℂ} (hf : Meromorphic f)
    (h : ∀ᶠ z in 𝓝 x, f z = 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
  have e := meromorphicOn_univ.mpr hf
  exact meromorphicOrderAt_eq_top_iff.mp
    (e.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ x)
      (mem_univ 0) (meromorphicOrderAt_eq_top_iff.mpr (h.filter_mono nhdsWithin_le_nhds)))

/-- No translate regular at zero, or constant, can agree with ℘ even locally. -/
theorem pole_obstruction {f : ℂ → ℂ} (hf : Meromorphic f) (h0 : AnalyticAt ℂ f 0)
    (he : ℘[L] =ᶠ[𝓝 x] f) : False := by
  have hh : ∀ᶠ z in 𝓝 x, (℘[L] - f) z = 0 := he.mono fun z h ↦ sub_eq_zero.mpr h
  have eq := vanish_at_origin (f := ℘[L] - f)
    (fun y ↦ (L.meromorphic_weierstrassP y).sub (hf y)) hh
  have e : ℘[L] =ᶠ[𝓝[≠] (0 : ℂ)] f := eq.mono fun z h ↦ sub_eq_zero.mp h
  have hge := h0.meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr e,L.order_weierstrassP 0 (zero_mem _)] at hge
  change ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) at hge
  exact (by decide : ¬ (0 : ℤ) ≤ -2) (WithTop.coe_le_coe.mp hge)

theorem isolated_derivative (hx : x ∉ L.lattice) :
    ∀ᶠ z in 𝓝[≠] x, ℘'[L] z ≠ 0 := by
  refine (L.analyticOnNhd_derivWeierstrassP x hx).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  exact ((vanish_at_origin L.meromorphic_derivWeierstrassP h).and
    (derivative_near_origin L)).exists.elim fun _ h ↦ h.2 h.1

theorem first (hx : x ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] x) x := by
  rw [← L.deriv_weierstrassP]
  exact (L.analyticOnNhd_weierstrassP x hx).differentiableAt.hasDerivAt

theorem second_aux (hx : x ∉ L.lattice) (hne : ℘'[L] x ≠ 0) :
    deriv ℘'[L] x = 6 * (℘[L] x * ℘[L] x) - L.g₂ / 2 := by
  have h := first L hx
  have hp := (L.analyticOnNhd_derivWeierstrassP x hx).differentiableAt.hasDerivAt
  have e : (fun z ↦ ℘'[L] z ^ 2) =ᶠ[𝓝 x]
      (fun z ↦ 4 * ℘[L] z ^ 3 - L.g₂ * ℘[L] z - L.g₃) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with z hz
    exact L.derivWeierstrassP_sq z hz
  have eq := (hp.pow 2).unique
    (((((h.pow 3).const_mul 4).sub (h.const_mul L.g₂)).sub_const L.g₃).congr_of_eventuallyEq e)
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℂ)) hne)
  norm_num at eq
  linear_combination eq

theorem second (hx : x ∉ L.lattice) :
    deriv ℘'[L] x = 6 * (℘[L] x * ℘[L] x) - L.g₂ / 2 := by
  have hu := (L.analyticOnNhd_derivWeierstrassP x hx).deriv
  have hv := L.analyticOnNhd_weierstrassP x hx
  have ha : AnalyticAt ℂ (fun z ↦ 6 * (℘[L] z * ℘[L] z) - L.g₂ / 2) x :=
    (analyticAt_const.mul (hv.mul hv)).sub analyticAt_const
  apply Eventually.self_of_nhds ((hu.frequently_eq_iff_eventually_eq ha).mp _)
  apply Eventually.frequently
  filter_upwards [punctured L x, isolated_derivative L hx] with z hz hn
  exact second_aux L hz hn

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
