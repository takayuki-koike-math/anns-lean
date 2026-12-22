module

public import ANNSUeda.Suspension.HorizontalPlaques

/-! # ANNS IV.7. Uniqueness of horizontal lifts for the nonlinear suspension. -/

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

variable {T : Type} [TopologicalSpace T] {F G : T → S.Surface}

/-- A continuous map tangent to the horizontal foliation in the topological
sense. This also applies to paths, which need not be differentiable. -/
def Horizontal (F : T → S.Surface) : Prop :=
  Continuous F ∧ ∀ (t : T) (a : ℂ), F t ∈ (S.chart a).source →
    ∀ᶠ v in 𝓝 t, S.wcoord a (F v) = S.wcoord a (F t)

theorem horizontal_of_chart (hc : Continuous F)
    (he : ∀ t, ∃ a, F t ∈ (S.chart a).source ∧
      ∀ᶠ v in 𝓝 t, S.wcoord a (F v) = S.wcoord a (F t)) :
    S.Horizontal F := by
  refine ⟨hc,fun t a ha => ?_⟩
  obtain ⟨b,hb,h⟩ := he t
  have hg := S.transverse ha hb
  filter_upwards [hc.continuousAt.eventually hg,h] with v he hv
  exact he.trans ((congrArg (S.change (S.chart b (F t)) (S.chart a (F t))) hv).trans
    hg.eq_of_nhds.symm)

theorem horizontal_point {b : T → ℂ} (hb : Continuous b) (hz : ∀ t, b t ∈ S.strip)
    (hw : w ∈ S.f.source) : S.Horizontal (fun t => S.point (b t,w)) := by
  let g := fun t => (b t,w)
  have hg : Continuous g := hb.prodMk continuous_const
  have hgw (t) : g t ∈ S.window := ⟨hz t,hw⟩
  refine S.horizontal_of_chart (S.continuous_point.comp_continuous hg hgw) ?_
  intro t
  have ht := S.box_self (hgw t)
  refine ⟨b t,(S.chart (b t)).map_target ht,?_⟩
  filter_upwards [hg.continuousAt ((S.open_box _).mem_nhds ht)] with v hv
  exact (S.wcoord_point hv).trans (S.wcoord_point ht).symm

theorem sheet_injective {a : ℂ} {x y : S.Surface} (hx : x ∈ (S.chart a).source)
    (hy : y ∈ (S.chart a).source) (hd : S.down x = S.down y)
    (hw : S.wcoord a x = S.wcoord a y) : x = y := by
  apply (S.chart a).injOn hx hy
  refine Prod.ext ?_ hw
  apply (S.lattice.liftChart a).symm.injOn
    ((S.chart a).map_source hx).2 ((S.chart a).map_source hy).2
  rw [S.lattice.liftChart_symm]
  exact (S.down_chart hx).symm.trans (hd.trans (S.down_chart hy))

theorem unique_horizontal [PreconnectedSpace T] (hf : S.Horizontal F)
    (hg : S.Horizontal G) (hd : ∀ v, S.down (F v) = S.down (G v)) {t : T}
    (ht : F t = G t) : F = G := by
  have he : IsLocallyConstant (fun v => F v = G v) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro v
    by_cases hv : F v = G v
    · obtain ⟨a,ha⟩ := S.chart_cover (F v)
      have ha' : G v ∈ (S.chart a).source := hv ▸ ha
      filter_upwards [hf.2 v a ha,hg.2 v a ha',
        hf.1.continuousAt ((S.chart a).open_source.mem_nhds ha),
        hg.1.continuousAt ((S.chart a).open_source.mem_nhds ha')] with y h1 h2 h3 h4
      exact propext (iff_of_true (S.sheet_injective h3 h4 (hd y)
        (h1.trans ((congrArg (S.wcoord a) hv).trans h2.symm))) hv)
    · filter_upwards [(isClosed_eq hf.1 hg.1).isOpen_compl.mem_nhds hv] with y hy
      exact propext (iff_of_false hy hv)
  exact funext fun v => Eq.mp (he.apply_eq_of_preconnectedSpace t v) ht

end Data

end
end ANNS.ChapterIV.Suspension
