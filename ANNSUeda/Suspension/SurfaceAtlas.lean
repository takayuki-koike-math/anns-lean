module

public import ANNSUeda.Suspension.Coordinates

/-! # ANNS IV.7. Holomorphic atlas on the suspension. -/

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

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

theorem change_at {a : ℂ} (hp : p ∈ S.window) (hq : q ∈ S.box a) (he : S.point p = S.point q) :
    S.chart a ∘ S.point =ᶠ[𝓝 p] S.move p q ∧ AnalyticAt ℂ (S.move p q) p := by
  obtain ⟨heq,ha,hr⟩ := S.movement hp hq.1 ((S.point_eq hp hq.1).mp he)
  have hh : AnalyticAt ℂ (S.move p q) p := slide_regular ha
  have hm := hh.continuousAt.eventually ((S.open_box a).eventually_mem
    (show S.move p q p ∈ S.box a by rwa [heq]))
  refine ⟨?_,hh⟩
  filter_upwards [hm,hr,S.open_window.mem_nhds hp] with z hz h hp'
  rw [Function.comp_apply,(S.point_eq hp' hz.1).mpr h,S.chart_point hz]

theorem chart_analytic {a : ℂ} (hp : p ∈ S.window) (hx : S.point p ∈ (S.chart a).source) :
    AnalyticAt ℂ (S.chart a ∘ S.point) p := by
  obtain ⟨he,ha⟩ := S.change_at hp ((S.chart a).map_source hx) (S.point_chart hx).symm
  exact ha.congr he.symm

theorem chart_cover (x : S.Surface) : ∃ a,x ∈ (S.chart a).source := by
  obtain ⟨p,hp,rfl⟩ := S.point_onto (mem_univ x)
  exact ⟨p.1,(S.chart p.1).map_target (S.box_self hp)⟩

instance : ChartedSpace (ℂ × ℂ) S.Surface where
  atlas := range S.chart
  chartAt x := S.chart (S.chart_cover x).choose
  mem_chart_source x := (S.chart_cover x).choose_spec
  chart_mem_atlas _ := ⟨_,rfl⟩

instance : IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ S.Surface := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a,rfl⟩ ⟨b,rfl⟩
  intro p hp
  exact (S.chart_analytic (a := b) (p := p) hp.1.1.1 hp.1.2).contDiffAt.contDiffWithinAt

theorem chart_maximal (a : ℂ) :
    S.chart a ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ × ℂ) ∞ S.Surface :=
  IsManifold.subset_maximalAtlas ⟨a,rfl⟩

theorem point_hol (hp : p ∈ S.window) :
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ S.point p :=
  contMDiffAt_symm_of_mem_maximalAtlas (S.chart_maximal p.1) (S.box_self hp)

end Data

end
end ANNS.ChapterIV.Suspension
