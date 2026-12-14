module

public import ANNS.ChapterI.GeodesicEquation

/-! # I.8.3–6. Equivalence of the tangent-bundle integral equation and the geodesic equation -/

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
    {c : ℝ → TangentBundle 𝓘(ℝ,E) M} {s : Set ℝ}

theorem geodesic_of_integral (hs : IsOpen s)
    (h : IsMIntegralCurveOn (I:=TI) c (nativeSpray g) s) : GeodesicOn g (position c) s := by
  have hv := velocity_of_integral g hs h
  refine ⟨fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt,?_⟩
  intro p t ht hp
  let q : TM := ⟨p,0⟩
  have hq : c t ∈ (TC q).source := (TangentBundle.mem_chart_source_iff _ _).mpr hp
  have hsol := chart_solution g h hs ht hq
  have he := velocity_germ hs h.continuousOn hv ht hq
  change HasDerivAt (chartAt E q.proj ∘ position c) (deriv (chartAt E q.proj ∘ position c) t) t ∧
    HasDerivAt (deriv (chartAt E q.proj ∘ position c))
      ((coordinateMetric g q.proj).spray.accel _ (deriv (chartAt E q.proj ∘ position c) t)) t
  rw [he.eq_of_nhds]
  exact ⟨hsol.position,hsol.velocity.congr_of_eventuallyEq he⟩

theorem integral_iff_geodesic (hs : IsOpen s) (hc : ContinuousOn c s) :
    IsMIntegralCurveOn (I:=TI) c (nativeSpray g) s ↔
      GeodesicOn g (position c) s ∧ HasVelocityOn c s := by
  constructor
  · exact fun h ↦ ⟨geodesic_of_integral g hs h,velocity_of_integral g hs h⟩
  rintro ⟨hg,hv⟩
  apply integral_of_chart_solution g hs hc
  intro t ht
  have hm := mem_chart_source (ModelProd E E) (c t)
  have he := velocity_germ hs hc hv ht hm
  have hd := (hg.2 (c t).proj t ht (mem_chart_source E _)).2
  rw [he.eq_of_nhds] at hd
  refine ⟨c t,hm,⟨(TangentBundle.mem_chart_target_iff _ _).mp ((TC (c t)).map_source hm),?_⟩⟩
  exact (hv.derivative ht hm).prodMk (hd.congr_of_eventuallyEq he.symm)

end ANNS.NormalGeometry
