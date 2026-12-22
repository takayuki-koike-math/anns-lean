module

public import ANNSUedaBridge.RotationLimit

/-! # ANNS V.3.6. Normality of iterates produces a normalized linearizing germ. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
namespace Germ
variable (G : Germ) {w : ℂ} {U : Set ℂ}

theorem linearizable_of_stable (hs : G.Stable) (hu : ‖G.multiplier‖ = 1) :
    G.Linearizable := by
  obtain ⟨V,hV,ho,hz⟩ := mem_nhds_iff.mp hs
  have ha (n : ℕ) : AnalyticOnNhd ℂ (G.average n) V :=
    fun _ h => analyticAt_const.mul ((show G.Trapped _ from hV h).analytic n)
  obtain ⟨g,φ,hφ,hg,hl⟩ := Uniformization.montel ho ha
    (fun _ sub _ => ⟨1,fun i _ hw => G.average_bound (hV (sub hw)) hu i⟩)
  have he : g 0 = 0 := tendsto_nhds_unique (hl.tendsto_at hz)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (G.average_zero (φ n)).symm))
  have hd := hl.deriv (Eventually.of_forall fun i =>
    (ha (φ i)).differentiableOn) ho
  have hh : deriv g 0 = 1 := by
    apply tendsto_nhds_unique (hd.tendsto_at hz)
    apply tendsto_const_nhds.congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
    exact (G.average_deriv hn.ne').symm
  obtain ⟨b,hb⟩ := Germ.represents (hg 0 hz) he (hh.trans_ne one_ne_zero)
  refine ⟨b,by unfold multiplier; rw [hb,hh],?_⟩
  filter_upwards [ho.mem_nhds hz,G.tendsto (ho.mem_nhds hz)] with w hw hw'
  rw [hb]
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique
    ((hl.tendsto_at (show G.e w ∈ V from hw')).sub
      ((hl.tendsto_at hw).const_mul G.multiplier))
    ((G.small_defect (hV hw) hu).comp hφ.tendsto_atTop)

end Germ

end
end ANNS.ChapterIV.Suspension
