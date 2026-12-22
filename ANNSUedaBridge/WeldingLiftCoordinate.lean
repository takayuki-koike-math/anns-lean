module

public import ANNSUedaBridge.HermanOptimal
public import ANNSUedaBridge.SmoothCounterexample

/-! # ANNS III.3.11. A smooth local logarithm for every continuous lift of a smooth circle map. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Welding
open Complex CircleKAM Herman _root_.ANNS.ChapterIII.Dynamics.Collar
open scoped ContDiff
variable {θ c x y r : ℝ} {k l u v F G H : ℂ → ℂ} {f : ℝ → ℝ} {d z w : ℂ}
  {g h : Circle ≃ₜ Circle} {T V : CircleDeg1Liftˣ}
theorem projected_log (hf : Continuous f) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, f y = f x + (Complex.log ((proj (f y):ℂ) / proj (f x))).im /
      (2*Real.pi) := by
  have hlim : Tendsto (fun y => 2*Real.pi*f y - 2*Real.pi*f x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using
      (show Continuous (fun y => 2*Real.pi*f y - 2*Real.pi*f x) from
        (continuous_const.mul hf).sub continuous_const).tendsto x
  filter_upwards [hlim.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with y h
  have e : (proj (f y):ℂ)/proj (f x) =
      Complex.exp (((2*Real.pi*f y - 2*Real.pi*f x : ℝ):ℂ)*I) := by
    rw [proj,proj,Circle.coe_exp,Circle.coe_exp,ofReal_sub,sub_mul,Complex.exp_sub]
  have v : (((2*Real.pi*f y - 2*Real.pi*f x : ℝ):ℂ)*I).im =
      2*Real.pi*f y - 2*Real.pi*f x := by simp
  rw [e,Complex.log_exp (by rw [v];exact h.1) (by rw [v];exact h.2.le),v,← mul_sub,
    mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0)]
  abel
end Welding
end
end ANNS.ChapterIII.Dynamics
