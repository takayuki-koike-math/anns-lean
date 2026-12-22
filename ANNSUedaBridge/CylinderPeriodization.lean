module

public import ANNSUedaBridge.CylinderFourier

/-! # ANNS III.3.12. A periodization with uniform Wiener bound. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


variable {U : ℝ → ℝ → ℂ}

/-- The vertical parameter comes first. -/
structure Patch (M : ℝ) (U : ℝ → ℝ → ℂ) : Prop where
  nonneg : 0 ≤ M
  cont : Continuous (uncurry U)
  row : ∀ y, Window (U y) (M * envelope y)

def periodize (A : ℝ) (U : ℝ → ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑' n, mode (freq A n) (fun y => sample A (U y) n) z

theorem Patch.continuous (d : Patch M U) (A : ℝ) (n : ℤ) :
    Continuous (fun y => sample A (U y) n) := by
  have hc := continuous_iff_continuousAt.mpr fun x => (wave_deriv (-freq A n) x).continuousAt
  unfold sample window
  exact (continuous_const (y := (1/A))).smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun y x => wave (-freq A n) x * U y x)
    ((hc.comp continuous_snd).mul d.cont) (-1/2) (1/2))

theorem Patch.source (d : Patch M U) (hA : 1 ≤ A) : Source A (16*M) (periodize A U) := by
  have hp := zero_lt_one.trans_le hA
  obtain ⟨hs,hb⟩ := mass_scale hp d.nonneg
  refine ⟨ℤ,id,_,fun i y => sample A (U y) i,hs,hb,fun i => ?_,fun z => ?_⟩
  · refine ⟨mul_nonneg (by have := d.nonneg; positivity) (mass_nonneg hp _),
      d.continuous _ _,fun y => ((d.row y).sample_bound hA i).trans_eq ?_⟩
    ring
  · apply Summable.hasSum
    apply Summable.of_norm_bounded ((d.row z.im).summable hA).norm
    intro i
    exact le_of_eq (mode_norm _ _ z)

theorem periodize_period (hA : 0 < A) (U : ℝ → ℝ → ℂ) :
    Periodic (periodize A U) (A:ℂ) := by
  intro z
  apply tsum_congr
  intro i
  exact mode_period hA i _ z

theorem Patch.eq (d : Patch M U) (hA : 1 ≤ A)
    (hx : z.re ∈ Ioc (-1/2) (-1/2 + A)) : periodize A U z = U z.im z.re :=
  ((d.row z.im).reconstruction hA hx).tsum_eq

theorem Patch.shift (d : Patch M U) (hA : 1 ≤ A)
    (hx : z.re - A ∈ Ioc (-1/2) (-1/2 + A)) : periodize A U z = U z.im (z.re - A) := by
  rw [← (periodize_period (zero_lt_one.trans_le hA) U).sub_eq z,d.eq hA]
  · simp
  · simpa using hx

end Renormalization
end
end ANNS.ChapterIII.Dynamics
