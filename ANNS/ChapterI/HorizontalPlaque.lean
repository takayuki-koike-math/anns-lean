module

public import ANNS.ChapterI.ParallelSection

/-! # I.8.68. The actual horizontal plaques, their projections and agreement -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)

variable [TopologicalSpace F] [ContinuousSMul G F]

abbrev point (i : ι) (v : F) (x : c.U i) : c.TotalSpace (F := F) :=
  c.chartLift i (x,v)

def horizontalPlaque (i : ι) (v : F) : Set (c.TotalSpace (F := F)) :=
  range (c.point i v)

theorem point_triv (i : ι) (v : F) (x : c.U i) :
    c.localTrivialization i (c.point i v x)=(x.val,v) := by
  rw [point,c.chartLift_transition i i x.property x.property,c.transition_self _ x.property,one_smul]

theorem point_embedding (i : ι) (v : F) : IsEmbedding (c.point i v) :=
  IsEmbedding.of_comp
    ((c.continuous_chartLift i).comp (continuous_id'.prodMk continuous_const)) c.continuous_projection
    (show IsEmbedding (c.projection ∘ c.point i v) from IsEmbedding.subtypeVal)

def plaqueEquiv (i : ι) (v : F) : c.U i ≃ₜ c.horizontalPlaque i v :=
  (c.point_embedding i v).toHomeomorph

theorem plaqueEquiv_proj (i : ι) (v : F) (x : c.U i) :
    c.projection (c.plaqueEquiv i v x).val=x.val := rfl

theorem mem_horizontalPlaque (i : ι) (v : F) (z : c.TotalSpace (F := F)) :
    z ∈ c.horizontalPlaque i v ↔ c.projection z ∈ c.U i ∧ (c.localTrivialization i z).2=v := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.property,congrArg Prod.snd (c.point_triv i v x)⟩
  · rintro ⟨hz,hv⟩
    let x : c.U i := ⟨c.projection z,hz⟩
    have hs := (c.localTrivialization i).mem_source.mpr hz
    refine ⟨x,(c.localTrivialization i).toOpenPartialHomeomorph.injOn
      (show c.point i v x ∈ (c.localTrivialization i).source from
        (c.localTrivialization i).mem_source.mpr hz) hs ?_⟩
    exact (c.point_triv i v x).trans (Prod.ext ((c.localTrivialization i).coe_fst hs).symm hv.symm)

theorem flat_transition_germ (hc : c.IsFlat) (i j : ι) {x : X} (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    ∀ᶠ y in 𝓝 x,c.transition i j y=c.transition i j x := by
  have h : x ∈ c.U i ∩ c.U j := ⟨hi,hj⟩
  rw [← map_nhds_subtypeVal_eq_nhds h (((c.isOpen_U i).inter (c.isOpen_U j)).mem_nhds h)]
  exact (IsLocallyConstant.iff_eventually_eq _).mp (hc i j) ⟨x,h⟩

theorem plaque_agreement (hc : c.IsFlat) {i j : ι} {v w : F}
    {z : c.TotalSpace (F := F)} (h : z ∈ c.horizontalPlaque i v) (h' : z ∈ c.horizontalPlaque j w) :
    ∀ᶠ a in 𝓝 z,a ∈ c.horizontalPlaque i v ↔ a ∈ c.horizontalPlaque j w := by
  obtain ⟨hi,hv⟩ := (c.mem_horizontalPlaque _ _ _).mp h
  obtain ⟨hj,hw⟩ := (c.mem_horizontalPlaque _ _ _).mp h'
  have ht := c.coordinate_change i j z hi hj
  rw [hv,hw] at ht
  have hp := (c.continuous_projection (F := F)).continuousAt (x := z)
  filter_upwards [hp.eventually ((c.isOpen_U i).eventually_mem hi),
    hp.eventually ((c.isOpen_U j).eventually_mem hj),
    hp.eventually (c.flat_transition_germ hc i j hi hj)] with a hai haj he
  rw [c.mem_horizontalPlaque,c.mem_horizontalPlaque,and_iff_right hai,and_iff_right haj,
    c.coordinate_change i j a hai haj,he,ht]
  exact (MulAction.injective _).eq_iff

end ANNS.CousinData.Cocycle
