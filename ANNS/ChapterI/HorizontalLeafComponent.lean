module

public import ANNS.ChapterI.FlatLeafTopology

/-! # I.8.68. Horizontal leaves coincide with connected components of the discrete companion -/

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

variable (hc : c.IsFlat) [LocallyPathConnectedSpace X]

omit [TopologicalSpace F] [ContinuousSMul G F] in
theorem sheet_neighborhood (d : c.DiscreteTotalSpace (F := F) hc) :
    ∃ (i : ι) (v : DiscreteCopy F) (x : c.U i), (c.discrete hc).point i v x=d ∧
      ∀ᶠ z in 𝓝 d,∃ y : c.U i,y ∈ connectedComponent x ∧ (c.discrete hc).point i v y=z := by
  obtain ⟨⟨i,x,v⟩,rfl⟩ := (c.discrete hc).gluingMap_surjective d
  exact ⟨i,v,x,rfl,c.point_nhds hc i v x⟩

theorem horizontal_eq_component (d : c.DiscreteTotalSpace (F := F) hc) :
    c.horizontal (c.forgetDiscrete hc d)=c.forgetDiscrete hc '' connectedComponent d := by
  let L (z : c.DiscreteTotalSpace (F := F) hc) :=
    c.forgetDiscrete hc z ∈ c.horizontal (c.forgetDiscrete hc d)
  have hl : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨i,v,x,hx,hn⟩ := c.sheet_neighborhood hc z
    filter_upwards [hn] with u hu
    obtain ⟨y,hy,he⟩ := hu
    have h : c.inPlaque (c.forgetDiscrete hc z) (c.forgetDiscrete hc u) :=
      ⟨i,v.ofTopology,x,y,hy,congrArg (c.forgetDiscrete hc) hx,congrArg (c.forgetDiscrete hc) he⟩
    have e := Relation.EqvGen.rel _ _ h
    exact propext ⟨fun hz ↦ Relation.EqvGen.trans _ _ _ hz (Relation.EqvGen.symm _ _ e),
      fun hz ↦ Relation.EqvGen.trans _ _ _ hz e⟩
  ext z
  constructor
  · intro hz
    have h := c.same_component_of_chain hc hz
    rw [Equiv.symm_apply_apply] at h
    exact ⟨(c.forgetDiscrete hc).symm z,h.symm ▸ mem_connectedComponent,
      (c.forgetDiscrete hc).apply_symm_apply _⟩
  · rintro ⟨u,hu,rfl⟩
    change L u
    rw [hl.apply_eq_of_isPreconnected isPreconnected_connectedComponent hu mem_connectedComponent]
    exact Relation.EqvGen.refl _

theorem leaf_chart_germ (d : c.DiscreteTotalSpace (F := F) hc) :
    ∃ (i : ι) (v : F),∀ᶠ z in 𝓝 d, c.projection (c.forgetDiscrete hc z) ∈ c.U i ∧
      c.localTrivialization i (c.forgetDiscrete hc z)=((c.discrete hc).projection z,v) := by
  obtain ⟨i,v,x,_,hn⟩ := c.sheet_neighborhood hc d
  refine ⟨i,v.ofTopology,?_⟩
  filter_upwards [hn] with z hz
  obtain ⟨y,_,rfl⟩ := hz
  exact ⟨y.property,c.point_triv i v.ofTopology y⟩

end ANNS.CousinData.Cocycle
