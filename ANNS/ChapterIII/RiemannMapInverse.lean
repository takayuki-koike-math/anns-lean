module

public import ANNS.ChapterIII.RiemannMapSeparation

/-! # ANNS III.2.176. The inverse of a univalent plane map is analytic. -/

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

theorem derivative_near (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hi : InjOn f U) (hz : z ∈ U) :
    ∀ᶠ x in 𝓝[≠] z,deriv f x ≠ 0 := by
  apply (hf z hz).deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) h)
  have hb (x : ℂ) (hx : x ∈ ball z r) : fderivWithin ℂ f (ball z r) x = 0 := by
    rw [fderivWithin_of_isOpen isOpen_ball hx]
    apply ContinuousLinearMap.ext
    intro y
    rw [fderiv_eq_smul_deriv,(show deriv f x = 0 from (ht hx).2),smul_zero]
    rfl
  apply varies ho hi hz
  filter_upwards [ball_mem_nhds z hr] with x hx
  exact not_not.mpr ((convex_ball z r).is_const_of_fderivWithin_eq_zero
    (hf.differentiableOn.mono (ht.trans inter_subset_left)) hb hx (mem_ball_self hr))

theorem continuous_inverse (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hi : InjOn f U) (hg : LeftInvOn g f U) (hz : z ∈ U) : ContinuousAt g (f z) := by
  rw [ContinuousAt,hg hz]
  apply Tendsto.mono_left _ (open_map ho hf hi hz)
  rw [tendsto_map'_iff]
  exact tendsto_id.congr' ((ho.eventually_mem hz).mono fun _ hx => (hg hx).symm)

theorem analytic_inverse (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hi : InjOn f U) (hg : LeftInvOn g f U) (hz : z ∈ U) : AnalyticAt ℂ g (f z) := by
  have he : ∀ᶠ y in 𝓝 (f z), y ≠ f z → DifferentiableAt ℂ g y := by
    apply Eventually.filter_mono (open_map ho hf hi hz)
    rw [eventually_map]
    filter_upwards [ho.mem_nhds hz,eventually_nhdsWithin_iff.mp (derivative_near ho hf hi hz)]
      with x hx hd h
    have hw : deriv f x ≠ 0 := hd (fun e => h (congrArg f e))
    refine (HasDerivAt.of_local_left_inverse (f:=f)
      (continuous_inverse ho hf hi hg hx) ?_ hw ?_).differentiableAt
    · rw [hg hx]; exact (hf x hx).differentiableAt.hasDerivAt
    · apply Eventually.filter_mono (open_map ho hf hi hx)
      rw [eventually_map]
      exact (ho.eventually_mem hx).mono fun _ hy => congrArg f (hg hy)
  obtain ⟨V,hV,hVo,hzV⟩ := _root_.mem_nhds_iff.mp he
  have hd : DifferentiableOn ℂ g V :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hVo.mem_nhds hzV)).mp
      ⟨fun x hx => (hV hx.1 hx.2).differentiableWithinAt,continuous_inverse ho hf hi hg hz⟩
  exact hd.analyticOnNhd hVo _ hzV

end ANNS.ChapterIII.Uniformization
