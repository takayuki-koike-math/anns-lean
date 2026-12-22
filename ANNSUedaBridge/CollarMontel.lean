module

public import ANNSUedaBridge.CollarAverages

/-! # ANNS III.3.12. A uniform inverse Schröder coordinate from a common trapping radius. -/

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
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


open ANNS.ChapterIII
variable {Y : Germ}

theorem uniform_limit (h : Confined Y.e δ (1/4)) (hp : 0 < δ)
    (a : AnalyticOnNhd ℂ Y.e (ball 0 (1/4))) (u : ‖Y.multiplier‖ = 1) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 δ) ∧ (∀ w ∈ ball (0:ℂ) δ, ‖g w‖ ≤ 1) ∧
      g 0 = 0 ∧ deriv g 0 = 1 ∧ ∀ᶠ w in 𝓝 (0:ℂ), g (Y.e w) = Y.multiplier*g w := by
  have hz : (0:ℂ) ∈ ball 0 δ := mem_ball_self hp
  have ha (n : ℕ) : AnalyticOnNhd ℂ (Y.average n) (ball 0 δ) :=
    fun _ e => (averages_control h a u e n).1
  obtain ⟨g,φ,hφ,hg,hl⟩ := Uniformization.montel isOpen_ball ha
    (fun _ sub _ => ⟨1,fun i _ hw => (averages_control h a u (sub hw) i).2⟩)
  have he : g 0 = 0 := tendsto_nhds_unique (hl.tendsto_at hz)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (Y.average_zero (φ n)).symm))
  have hd := hl.deriv (Eventually.of_forall fun i =>
    (ha (φ i)).differentiableOn) isOpen_ball
  have hh : deriv g 0 = 1 := by
    apply tendsto_nhds_unique (hd.tendsto_at hz)
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
    exact (Y.average_deriv hn.ne').symm
  refine ⟨_,hg,fun w hw => le_of_tendsto (hl.tendsto_at hw).norm
    (Eventually.of_forall fun i => (averages_control h a u hw (φ i)).2),he,hh,?_⟩
  filter_upwards [ball_mem_nhds 0 hp,Y.tendsto (ball_mem_nhds 0 hp),
    h.stable hp a.differentiableOn] with w hw hw' h'
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique
    ((hl.tendsto_at (show Y.e w ∈ ball 0 δ from hw')).sub
      ((hl.tendsto_at hw).const_mul Y.multiplier))
    ((Y.small_defect h' u).comp hφ.tendsto_atTop)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
