module

public import ANNS.ChapterI.NativeNormalChart
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! # I.8.3–6. Transferring the time-one family through a tangent chart -/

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


variable [FiniteDimensional ℝ E] (g : NativeMetric E M) (p : M)
    {z : TangentBundle 𝓘(ℝ,E) M}

def patch : Set (TangentBundle MI M) :=
  (TC (zeroVector p)).source ∩
    chartPair (zeroVector p) ⁻¹' (normal g p).family.base

theorem patch_open : IsOpen (patch g p) := by
  let a := zeroVector (E:=E) p
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have ho := (TC a).open_source.mem_nhds hz.1
  have hc : ContinuousAt (chartPair a) z := (TC a).continuousAt hz.1
  exact inter_mem ho (hc.preimage_mem_nhds ((normal g p).family.open_base.mem_nhds hz.2))

theorem vertical_mem (v : E) (hv : v ∈ (expChart g p).source) :
    (⟨p,v⟩ : TM) ∈ patch g p := by
  refine ⟨(TangentBundle.mem_chart_source_iff _ _).mpr (mem_chart_source E p),?_⟩
  rw [mem_preimage,vector_chart]
  rw [exp_source] at hv
  exact (normal g p).inside _ hv

def pathAt (z : TangentBundle 𝓘(ℝ,E) M) (t : ℝ) : TangentBundle MI M :=
  chartBack (zeroVector p) ((normal g p).family.path (chartPair (zeroVector p) z) t)

theorem path_initial (hz : z ∈ patch g p) : pathAt g p z 0=z := by
  rw [pathAt,(normal g p).family.initial _ hz.2]
  exact (TC (zeroVector p)).left_inv hz.1

theorem path_isIntegral (hz : z ∈ patch g p) :
    IsMIntegralCurveOn (I:=TI) (pathAt g p z) (nativeSpray g) Time := by
  let a := zeroVector (E:=E) p
  let γ := (normal g p).family.path (chartPair a z)
  have hs : ∀ t ∈ Time,(coordinateMetric g p).spray.Solves γ t :=
    (normal g p).family.solves _ hz.2
  have hm : ∀ t ∈ Time,γ t ∈ (TC a).target :=
    fun t ht ↦ (TangentBundle.mem_chart_target_iff _ _).mpr (hs t ht).1
  have hc : ContinuousOn γ Time := fun t ht ↦ (hs t ht).2.continuousAt.continuousWithinAt
  apply integral_of_chart_solution g isOpen_Ioo ((TC a).symm.continuousOn.comp hc hm)
  intro t ht
  refine ⟨a,(TC a).map_target (hm t ht),?_⟩
  have he : chartPair a ∘ pathAt g p z =ᶠ[𝓝 t] γ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ (TC a).right_inv (hm u hu)
  change (coordinateMetric g p).spray.Solves (chartPair a ∘ pathAt g p z) t
  unfold Spray.Solves
  rw [he.eq_of_nhds]
  exact ⟨(hs t ht).1,(hs t ht).2.congr_of_eventuallyEq he⟩

theorem time_one (z : TangentBundle 𝓘(ℝ,E) M) :
    (pathAt g p z 1).proj=(chartAt E p).symm
      ((normal g p).family.endPoint (chartPair (zeroVector p) z)) := rfl

theorem time_one_vertical (v : TangentSpace MI p) :
    (pathAt g p (⟨p,v⟩ : TM) 1).proj=expChart g p v := by
  rw [time_one,vector_chart]
  change _=(chartAt E p).symm ((normal g p).coord v)
  rw [(normal g p).exp_eq];rfl

end ANNS.NormalGeometry
