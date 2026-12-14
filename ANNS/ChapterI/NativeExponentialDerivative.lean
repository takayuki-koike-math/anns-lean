module

public import ANNS.ChapterI.SmoothExponential

/-! # I.8.3–6. The full native differential along the zero section -/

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

variable [T2Space M]

theorem endPoint_coordinates :
    (chartAt E p ∘ exponential g ∘ chartBack (zeroVector p))
      =ᶠ[𝓝 ((chartAt E p p,(0:E)) : E × E)] (normal g p).family.endPoint := by
  let a := zeroVector (E:=E) p
  have h : (chartAt E p p,(0:E))=chartPair a a := (vector_chart p 0).symm
  rw [h]
  have hm := mem_chart_source (ModelProd E E) a
  have ht := (TC a).map_source hm
  have hc : ContinuousAt (chartBack a) (chartPair a a) := (TC a).continuousAt_symm ht
  have hh : chartBack a (chartPair a a) ∈ patch g p := by
    have hv : a ∈ patch g p := vertical_mem g p 0 (zero_mem g p)
    rwa [show chartBack a (chartPair a a)=a from (TC a).left_inv hm]
  filter_upwards [(normal g p).family.open_base.mem_nhds
    (show chartPair a a ∈ (normal g p).family.base by rw [← h];exact (normal g p).inside _ (normal g p).origin),
    hc.preimage_mem_nhds ((patch_open g p).mem_nhds hh),(TC a).open_target.mem_nhds ht] with z hz hz' ht'
  change chartAt E p (exponential g (chartBack a z))=_
  have hid : chartPair (zeroVector p) (chartBack a z)=z := (TC a).right_inv ht'
  rw [exp_on_patch g p hz',hid,(chartAt E p).right_inv ((normal g p).family.target hz)]

theorem vertical_horizontal_derivative (w : E × E) :
    fderiv ℝ (chartAt E p ∘ exponential g ∘ chartBack (zeroVector p))
      (chartAt E p p,(0:E)) w=w.1+w.2 := by
  rw [(endPoint_coordinates g p).fderiv_eq]
  exact (normal g p).family.differential ((normal g p).inside _ (normal g p).origin) w

theorem normal_path {v : TangentSpace MI p} (hv : v ∈ (normalMap g p).source) :
    ∃ c : ℝ → TM, c 0=⟨p,v⟩ ∧ position c 1=normalMap g p v ∧
      GeodesicOn g (position c) Time ∧ HasVelocityOn c Time := by
  obtain ⟨hz,he⟩ := (normal_neighborhood g p).2.2.1 v hv
  obtain ⟨c,hc,hc',hi⟩ := exists_path g hz
  exact ⟨c,hc,hc'.trans he.symm,(integral_iff_geodesic g isOpen_Ioo hi.continuousOn).mp hi⟩

end ANNS.NormalGeometry
