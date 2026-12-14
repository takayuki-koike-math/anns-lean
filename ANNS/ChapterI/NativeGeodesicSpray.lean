module

public import ANNS.ChapterI.TangentChartOverlap

/-! # I.8.3–6. The geodesic vector field on the full tangent bundle -/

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



def chartPair (p z : TM) : E × E := TC p z

def chartBack (p : TM) (w : E × E) : TangentBundle MI M := (TC p).symm w

theorem double_change (p q z : TM) :
    tangentCoordChange TI p q z =
      fderiv ℝ (chartPair q ∘ chartBack p) (chartPair p z) := by
  have hu : range TI=univ := by
    apply eq_univ_of_forall
    exact fun z ↦ ⟨z,rfl⟩
  rw [tangentCoordChange_def,hu,fderivWithin_univ]
  rfl

variable [FiniteDimensional ℝ E] (g : NativeMetric E M)

def nativeSpray (z : TangentBundle 𝓘(ℝ,E) M) : TangentSpace TI z :=
  (coordinateMetric g z.proj).spray.field (TC z z)

theorem nativeSpray_in_chart (p : TM) {z : TM} (hz : z ∈ (TC p).source) :
    tangentCoordChange TI z p z (nativeSpray g z)=
      (coordinateMetric g p.proj).spray.field (TC p z) := by
  have h0 := mem_chart_source (ModelProd E E) z
  have hh : TC z z ∈ ((TC z).symm.trans (TC p)).source :=
    ⟨(TC z).map_source h0,by change (TC z).symm (TC z z) ∈ (TC p).source;rwa [(TC z).left_inv h0]⟩
  have h := (transition g z.proj p.proj (metric_source hh)).lift (z:=TC z z)
  rw [lifted_overlap h0 hz] at h
  rw [double_change]
  have he : (chartPair p ∘ chartBack z) =ᶠ[𝓝 (chartPair z z)]
      liftMap (overlapMap z.proj p.proj) := lifted_near hh
  rw [he.fderiv_eq]
  exact h

theorem nativeSpray_smooth :
    ContMDiff TI (ModelWithCorners.prod TI 𝓘(ℝ,E × E)) ∞
      (fun z : TM ↦ (⟨z,nativeSpray g z⟩ : TangentBundle TI (TangentBundle MI M))) := by
  intro p
  apply (Bundle.contMDiffAt_section_iff p).mpr
  have hp := mem_chart_source (ModelProd E E) p
  have hs := (coordinateMetric g p.proj).spray.field_smooth
  have hm : TC p p ∈ ((coordinateMetric g p.proj).spray.domain ×ˢ univ) :=
    ⟨(TangentBundle.mem_chart_target_iff _ p).mp ((TC p).map_source hp),trivial⟩
  have hd := hs.contDiffAt (((chartAt E p.proj).open_target.prod isOpen_univ).mem_nhds hm)
  have hc : ContMDiffAt TI 𝓘(ℝ,E × E) ∞ (chartPair p) p := by
    rw [contMDiffAt_iff]
    refine ⟨(TC p).continuousAt hp,?_⟩
    apply contDiffWithinAt_id.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds ((TC p).open_target.mem_nhds ((TC p).map_source hp))]
          with w hw
      exact (TC p).right_inv hw
    · exact (TC p).right_inv ((TC p).map_source hp)
  apply (hd.contMDiffAt.comp p hc).congr_of_eventuallyEq
  filter_upwards [(TC p).open_source.mem_nhds hp] with z hz
  rw [TangentBundle.trivializationAt_apply]
  exact nativeSpray_in_chart g p hz

end ANNS.NormalGeometry
