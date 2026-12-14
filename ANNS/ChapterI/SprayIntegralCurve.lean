module

public import ANNS.ChapterI.NativeGeodesicSpray
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-! # I.8.3–6. Integral curves in a single chart and in every tangent chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalGeometry

open Bundle IsManifold
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "MI" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle MI M
local notation "TI" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TC" => chartAt (ModelProd E E)



variable [FiniteDimensional ℝ E] (g : NativeMetric E M)
    {c : ℝ → TangentBundle 𝓘(ℝ,E) M} {s : Set ℝ} {t : ℝ}

theorem chart_solution_change (hc : ContinuousAt c t) {p q : TM}
    (hp : c t ∈ (TC p).source) (hq : c t ∈ (TC q).source)
    (h : (coordinateMetric g p.proj).spray.Solves (chartPair p ∘ c) t) :
    (coordinateMetric g q.proj).spray.Solves (chartPair q ∘ c) t := by
  have he : chartPair q ∘ c =ᶠ[𝓝 t] liftMap (overlapMap p.proj q.proj) ∘ (chartPair p ∘ c) := by
    filter_upwards [hc.preimage_mem_nhds ((TC p).open_source.mem_nhds hp),
      hc.preimage_mem_nhds ((TC q).open_source.mem_nhds hq)] with a ha hb
    exact (lifted_overlap ha hb).symm
  have hh : TC p (c t) ∈ ((TC p).symm.trans (TC q)).source :=
    ⟨(TC p).map_source hp,by change (TC p).symm (TC p (c t)) ∈ (TC q).source;rwa [(TC p).left_inv hp]⟩
  have H := transition g p.proj q.proj (metric_source hh)
  refine ⟨(TangentBundle.mem_chart_target_iff _ q).mp ((TC q).map_source hq),?_⟩
  have hd := ((lift_smooth (z:=chartPair p (c t)) H.smooth).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t h.2
  have he' := he.eq_of_nhds
  simp only [comp_apply] at hd he'
  rw [H.lift (z:=chartPair p (c t)),← he'] at hd
  exact hd.congr_of_eventuallyEq he

theorem chart_solution (h : IsMIntegralCurveOn (I:=TI) c (nativeSpray g) s)
    (hs : IsOpen s) (ht : t ∈ s) {p : TM} (hp : c t ∈ (TC p).source) :
    (coordinateMetric g p.proj).spray.Solves (chartPair p ∘ c) t := by
  have ha := h.isMIntegralCurveAt (hs.mem_nhds ht)
  have hm := mem_chart_source (ModelProd E E) (c t)
  apply chart_solution_change g ha.continuousAt hm hp
  refine ⟨(TangentBundle.mem_chart_target_iff _ _).mp ((TC (c t)).map_source hm),?_⟩
  have hd := ha.eventually_hasDerivAt.self_of_nhds
  rw [tangentCoordChange_self (mem_extChartAt_source (I:=TI) _)] at hd
  exact hd

theorem integral_of_chart_solution (hs : IsOpen s) (hc : ContinuousOn c s)
    (h : ∀ t ∈ s, ∃ p : TM, c t ∈ (TC p).source ∧
      (coordinateMetric g p.proj).spray.Solves (chartPair p ∘ c) t) :
    IsMIntegralCurveOn (I:=TI) c (nativeSpray g) s := by
  intro t ht
  obtain ⟨p,hp,hp'⟩ := h t ht
  have hc' := hc.continuousAt (hs.mem_nhds ht)
  have hd := (chart_solution_change g hc' hp (mem_chart_source _ _) hp').2
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨hc',?_⟩
  apply HasDerivWithinAt.hasFDerivWithinAt
  simp only [mfld_simps,hasDerivWithinAt_univ,comp_def,extChartAt]
  exact hd

end ANNS.NormalGeometry
