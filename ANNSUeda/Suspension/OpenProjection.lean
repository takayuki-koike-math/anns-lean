module

public import ANNSUeda.Suspension.Slides

/-! # ANNS IV.7. The projection from the open strip is an open quotient. -/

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

instance : TopologicalSpace S.Surface := inferInstanceAs (TopologicalSpace (Quotient S.relation))

theorem quotient : Topology.IsQuotientMap S.proj := isQuotientMap_quotient_mk' (s := S.relation)

theorem continuous_proj : Continuous S.proj := S.quotient.continuous

theorem open_proj : IsOpenMap S.proj := by
  intro U hU
  apply S.quotient.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨y,hy,he⟩ := hx
  obtain ⟨heq,ha,hr⟩ := S.movement x.property y.property ((S.proj_eq x y).mp he.symm)
  have h₁ : Tendsto (Subtype.val : S.window → ℂ × ℂ) (𝓝 x) (𝓝 x.val) :=
    continuous_subtypeVal.tendsto x
  have h₂ : Tendsto (S.move x.val y.val ∘ Subtype.val) (𝓝 x) (𝓝 y.val) := by
    have h : AnalyticAt ℂ (S.move x.val y.val) x.val := slide_regular ha
    simpa only [heq] using h.continuousAt.tendsto.comp h₁
  have hV := S.open_window.isOpenMap_subtypeVal _ hU
  filter_upwards [h₁.eventually hr,h₂.eventually (hV.eventually_mem
    (show y.val ∈ Subtype.val '' U from ⟨y,hy,rfl⟩))] with z hz hz'
  obtain ⟨w,hw,hwe⟩ := hz'
  refine ⟨w,hw,((S.proj_eq z w).mpr ?_).symm⟩
  rw [hwe]
  exact hz

instance : SecondCountableTopology S.Surface :=
  TopologicalSpace.Quotient.secondCountableTopology (S := S.relation) S.open_proj

end Data

end
end ANNS.ChapterIV.Suspension
