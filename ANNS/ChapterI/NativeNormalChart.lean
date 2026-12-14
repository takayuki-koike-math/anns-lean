module

public import ANNS.ChapterI.NativeGeodesicEquation

/-! # I.8.3–6. Normal coordinates in the preferred tangent frame at the center -/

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

abbrev Time := Ioo (-2:ℝ) 2

theorem zero_time : 0 ∈ Time := by constructor <;> norm_num
theorem one_time : 1 ∈ Time := by constructor <;> norm_num

def zeroVector (p : M) : TangentBundle 𝓘(ℝ,E) M := ⟨p,0⟩

omit [FiniteDimensional ℝ E] in
theorem vector_chart (v : TangentSpace MI p) :
    chartPair (zeroVector p) (⟨p,v⟩ : TM)=(chartAt E p p,v) := by
  rw [chartPair,tangent_value]
  exact Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source (I:=MI) _))

def normal : Spray.NormalChart (coordinateMetric g p).spray (chartAt E p p) :=
  ((coordinateMetric g p).normal ((chartAt E p).map_source (mem_chart_source _ _))).some

def expChart : OpenPartialHomeomorph E M :=
  (normal g p).coord.trans (chartAt E p).symm

theorem exp_source : (expChart g p).source=(normal g p).coord.source := by
  ext v
  exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,(normal g p).subset ((normal g p).coord.map_source h)⟩⟩

theorem exp_zero : expChart g p 0=p := by
  change (chartAt E p).symm ((normal g p).coord 0)=p
  rw [(normal g p).center,(chartAt E p).left_inv (mem_chart_source _ _)]

theorem zero_mem : 0 ∈ (expChart g p).source := by
  rw [exp_source]
  exact (normal g p).origin

theorem center_mem : p ∈ (expChart g p).target :=
  by
    have hh := (expChart g p).map_source (zero_mem g p)
    rwa [exp_zero] at hh

theorem exp_smooth : ContMDiffOn MI MI ∞ (expChart g p) (expChart g p).source := by
  rw [exp_source]
  exact (contMDiffOn_chart_symm (I:=MI) (x:=p)).comp (normal g p).smooth.contMDiffOn
    (fun v hv ↦ (normal g p).subset ((normal g p).coord.map_source hv))

theorem exp_inverse_smooth :
    ContMDiffOn MI MI ∞ (expChart g p).symm (expChart g p).target := by
  exact (normal g p).inverse_smooth.contMDiffOn.comp
    ((contMDiffOn_chart (I:=MI) (x:=p)).mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)

end ANNS.NormalGeometry
