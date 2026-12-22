module

public import ANNSUedaBridge.FormalModelCenter

/-! # ANNS IV.7.4. Analytic representatives at corresponding points and their inverses. -/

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
open ANNS.ChapterIII.SmallCycles SmoothCurve
open Infinitesimal Ueda.Formal Ueda.Geometry
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}
variable {p : S.center}

variable {T : Data} {q : T.center} {h k : ℂ → ℂ}

/-- Local change of transverse variable in a specified strip chart. -/
def stripLift (T : Data) (a : ℂ) (h : ℂ → ℂ) (x : S.Surface) : T.Surface :=
  T.point ((S.chart a x).1,h (S.wcoord a x))

theorem coord_tends (hi : p.val ∈ (S.chart a).source) :
    Tendsto (S.wcoord a) (𝓝 p.val) (𝓝 0) := by
  have hc := ((S.chart a).continuousAt hi).snd.tendsto
  rw [(S.chart_center hi).mp p.property] at hc
  exact hc

theorem transverse_box (hi : p.val ∈ (S.chart a).source)
    (hj : q.val ∈ (T.chart a).source) (he : T.chart a q.val = S.chart a p.val)
    (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) :
    ∀ᶠ x in 𝓝 p.val, ((S.chart a x).1,h (S.wcoord a x)) ∈ T.box a := by
  have hc := (((S.chart a).continuousAt hi).fst.tendsto).prodMk_nhds
    (hh.continuousAt.tendsto.comp (S.coord_tends hi))
  apply hc ((T.open_box a).mem_nhds _)
  rw [h0,← (S.chart_center hi).mp p.property,Prod.mk.eta,← he]
  exact (T.chart a).map_source hj

def localLift (hi : p.val ∈ (S.chart a).source)
    (hj : q.val ∈ (T.chart a).source) (he : T.chart a q.val = S.chart a p.val)
    (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) : PointMap p q where
  f := S.stripLift T a h
  fixed := by
    unfold stripLift wcoord
    rw [← he,(T.chart_center hj).mp q.property,h0,← (T.chart_center hj).mp q.property,
      Prod.mk.eta,T.point_chart hj]
  hol := by
    filter_upwards [(S.chart a).open_source.mem_nhds hi,S.transverse_box hi hj he hh h0,
      (S.coord_tends hi).eventually hh.eventually_analyticAt] with x hx ht hu
    change AnalyticAt ℂ h (S.chart a x).2 at hu
    let g := fun z : ℂ × ℂ => (z.1,h z.2)
    have hg : ContDiffAt ℂ ∞ g (S.chart a x) :=
      contDiffAt_fst.prodMk (hu.contDiffAt.comp (S.chart a x) contDiffAt_snd)
    exact (T.point_hol ht.1).comp x
      (hg.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas (S.chart_maximal a) hx))
  center := by
    filter_upwards [(S.chart a).open_source.mem_nhds hi,S.transverse_box hi hj he hh h0]
      with x hx ht
    intro hc
    apply (T.point_center ht.1).mpr
    change h (S.chart a x).2 = 0
    rw [(S.chart_center hx).mp hc,h0]

theorem lift_inverse (hi : p.val ∈ (S.chart a).source)
    (hj : q.val ∈ (T.chart a).source) (he : T.chart a q.val = S.chart a p.val)
    (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) (hk : k ∘ h =ᶠ[𝓝 0] id) :
    T.stripLift S a k ∘ S.stripLift T a h =ᶠ[𝓝 p.val] id := by
  filter_upwards [(S.chart a).open_source.mem_nhds hi,S.transverse_box hi hj he hh h0,
    (S.coord_tends hi).eventually hk] with x hx ht hu
  change k (h (S.chart a x).2) = (S.chart a x).2 at hu
  unfold wcoord at ht
  simp only [comp_apply,stripLift,wcoord,T.chart_point ht,hu,id]
  exact S.point_chart hx

end Data

end
end ANNS.ChapterIV.Suspension
