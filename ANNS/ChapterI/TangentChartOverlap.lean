module

public import ANNS.ChapterI.NativeMetricChange
public import ANNS.ChapterI.LiftedMetricChange

/-! # I.8.3–6. The actual tangent-chart transition is the first derivative lift -/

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



theorem tangent_change (p q x : M) :
    tangentCoordChange MI p q x=fderiv ℝ (overlapMap p q) (chartAt E p x) := by
  simp only [tangentCoordChange_def,extChartAt,mfld_simps,fderivWithin_univ]
  rfl

theorem tangent_value (p z : TM) :
    TC p z=(chartAt E p.proj z.proj,tangentCoordChange MI z.proj p.proj z.proj z.snd) := by
  apply Prod.ext
  · rfl
  · change (trivializationAt E (TangentSpace MI) p.proj z).2=_
    rw [TangentBundle.trivializationAt_apply];rfl

theorem lifted_overlap {p q z : TM} (hp : z ∈ (TC p).source) (hq : z ∈ (TC q).source) :
    liftMap (overlapMap p.proj q.proj) (TC p z)=TC q z := by
  rw [tangent_value,tangent_value,liftMap]
  have hx := (TangentBundle.mem_chart_source_iff z p).mp hp
  have hy := (TangentBundle.mem_chart_source_iff z q).mp hq
  have ha : z.proj ∈ (extChartAt MI z.proj).source := mem_extChartAt_source _
  have hb : z.proj ∈ (extChartAt MI p.proj).source := by simpa only [mfld_simps] using hx
  have hc : z.proj ∈ (extChartAt MI q.proj).source := by simpa only [mfld_simps] using hy
  apply Prod.ext
  · change chartAt E q.proj ((chartAt E p.proj).symm (chartAt E p.proj z.proj))=_
    rw [(chartAt E p.proj).left_inv hx]
  · simp only [← tangent_change]
    exact tangentCoordChange_comp (I:=MI) ⟨⟨ha,hb⟩,hc⟩

theorem lifted_near {p q : TM} {z : E × E} (h : z ∈ ((TC p).symm.trans (TC q)).source) :
    (⇑(TC q) ∘ ⇑(TC p).symm) =ᶠ[𝓝 z] liftMap (overlapMap p.proj q.proj) := by
  filter_upwards [((TC p).symm.trans (TC q)).open_source.mem_nhds h] with w hw
  have H := lifted_overlap ((TC p).map_target hw.1) hw.2
  rw [(TC p).right_inv hw.1] at H
  exact H.symm

theorem metric_source {p q : TM} {z : E × E} (h : z ∈ ((TC p).symm.trans (TC q)).source) :
    z.1 ∈ (overlapMap p.proj q.proj).source :=
  ⟨(TangentBundle.mem_chart_target_iff _ p).mp h.1,(TangentBundle.mem_chart_source_iff _ q).mp h.2⟩

end ANNS.NormalGeometry
