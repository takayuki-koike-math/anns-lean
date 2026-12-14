module

public import ANNS.ChapterI.HorizontalGraphLeaf

/-! # I.8.68. The discrete companion gives the topology on horizontal leaves -/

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

variable (hc : c.IsFlat)

/-- Forget the discrete topology on the fiber, retaining all points and the projection. -/
def forgetDiscrete : c.DiscreteTotalSpace (F := F) hc ≃ c.TotalSpace (F := F) where
  toFun z := ⟨z.proj,(show DiscreteCopy F from z.2).ofTopology⟩
  invFun z := ⟨z.proj,WithTopology.toTopology ⊥ z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem forget_point (i : ι) (v : DiscreteCopy F) (x : c.U i) :
    c.forgetDiscrete hc ((c.discrete hc).point i v x)=c.point i v.ofTopology x := rfl

theorem same_component_of_plaque {z u : c.TotalSpace (F := F)} (h : c.inPlaque z u) :
    connectedComponent ((c.forgetDiscrete hc).symm z)=connectedComponent ((c.forgetDiscrete hc).symm u) := by
  obtain ⟨i,v,x,y,hy,rfl,rfl⟩ := h
  let w := WithTopology.toTopology (⊥ : TopologicalSpace F) v
  let f := (c.discrete hc).point i w
  have hpre : IsPreconnected (f '' connectedComponent x) :=
    isPreconnected_connectedComponent.image _ ((c.discrete hc).point_embedding i w).continuous.continuousOn
  have hsub := hpre.subset_connectedComponent (mem_image_of_mem f (mem_connectedComponent (x := x)))
  exact connectedComponent_eq (hsub (mem_image_of_mem f hy))

theorem same_component_of_chain {z u : c.TotalSpace (F := F)} (h : u ∈ c.horizontal z) :
    connectedComponent ((c.forgetDiscrete hc).symm z)=connectedComponent ((c.forgetDiscrete hc).symm u) := by
  change Relation.EqvGen c.inPlaque z u at h
  induction h with
  | rel _ _ h => exact c.same_component_of_plaque hc h
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

omit [TopologicalSpace F] [ContinuousSMul G F] in
theorem point_nhds [LocallyPathConnectedSpace X] (i : ι) (v : DiscreteCopy F) (x : c.U i) :
    ∀ᶠ z in 𝓝 ((c.discrete hc).point i v x),
      ∃ y : c.U i,y ∈ connectedComponent x ∧ (c.discrete hc).point i v y=z := by
  let : LocallyPathConnectedSpace (c.U i) := (c.isOpen_U i).locallyPathConnectedSpace
  have ho : IsOpen (connectedComponent x ×ˢ ({v} : Set (DiscreteCopy F))) :=
    isClopen_connectedComponent.isOpen.prod (isOpen_discrete _)
  have hm : (c.discrete hc).point i v x ∈ (c.discrete hc).chartLift i ''
      (connectedComponent x ×ˢ ({v} : Set (DiscreteCopy F))) :=
    ⟨(x,v),⟨mem_connectedComponent,rfl⟩,rfl⟩
  filter_upwards [((c.discrete hc).isOpenMap_chartLift i _ ho).mem_nhds hm] with z hz
  obtain ⟨⟨y,v'⟩,⟨hy,hv⟩,rfl⟩ := hz
  change v'=v at hv
  subst v'
  exact ⟨y,hy,rfl⟩

end ANNS.CousinData.Cocycle
