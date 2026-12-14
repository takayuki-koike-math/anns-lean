module

public import ANNS.ChapterI.FlatTransport
public import ANNS.ChapterI.ConnectedCovering
public import Mathlib.Topology.WithTopology
public import Mathlib.Algebra.Group.TransferInstance

/-! # Discretizing a flat bundle, ANNS I.7.28–30

Only the transition maps are required to be locally constant. The original
group topology need not be discrete, and its action on the original fiber
does not have to be continuous for the discrete fiber topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle

namespace ANNS.CousinData

abbrev DiscreteCopy (A : Type*) := WithTopology A ⊥

instance discreteCopy_discrete (A : Type*) : DiscreteTopology (DiscreteCopy A) := by
  constructor
  apply le_antisymm
  · intro s hs
    exact (WithTopology.isOpen_iff (⊥ : TopologicalSpace A)).mpr trivial
  · exact bot_le

instance discreteCopy_group (G : Type*) [Group G] : Group (DiscreteCopy G) :=
  (WithTopology.equiv G ⊥).group

instance discreteCopy_action (G F : Type*) [Group G] [MulAction G F] :
    MulAction (DiscreteCopy G) (DiscreteCopy F) where
  smul g v := WithTopology.toTopology ⊥ (g.ofTopology • v.ofTopology)
  one_smul v := by apply WithTopology.ext; exact one_smul G v.ofTopology
  mul_smul g h v := by apply WithTopology.ext; exact mul_smul g.ofTopology h.ofTopology v.ofTopology

instance discreteCopy_continuousSMul (G F : Type*) [Group G] [MulAction G F] :
    ContinuousSMul (DiscreteCopy G) (DiscreteCopy F) :=
  ⟨continuous_of_discreteTopology⟩

instance discreteCopy_faithful (G F : Type*) [Group G] [MulAction G F] [FaithfulSMul G F] :
    FaithfulSMul (DiscreteCopy G) (DiscreteCopy F) where
  eq_of_smul_eq_smul h := by
    apply WithTopology.ext
    apply eq_of_smul_eq_smul (α := F)
    intro v
    exact congrArg WithTopology.ofTopology (h (WithTopology.toTopology ⊥ v))

instance discreteCopy_cancel (G F : Type*) [Group G] [MulAction G F] [IsCancelSMul G F] :
    IsCancelSMul (DiscreteCopy G) (DiscreteCopy F) where
  right_cancel' g h v he := by
    apply WithTopology.ext
    exact IsCancelSMul.right_cancel _ _ v.ofTopology (congrArg WithTopology.ofTopology he)

def discreteGroupEquiv (G : Type*) [Group G] : DiscreteCopy G ≃* G where
  toEquiv := WithTopology.equiv G ⊥
  map_mul' _ _ := rfl

namespace Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (c : Cocycle ι X G)

/-- Flatness is local constancy on each overlap, with no extension condition outside it. -/
def IsFlat : Prop := ∀ i j,IsLocallyConstant
  (fun x : ↥(c.U i ∩ c.U j) ↦ c.transition i j x)

def discrete (hc : c.IsFlat) : Cocycle ι X (DiscreteCopy G) where
  U := c.U
  isOpen_U := c.isOpen_U
  cover := c.cover
  transition i j x := WithTopology.toTopology ⊥ (c.transition i j x)
  continuousOn_transition i j := continuousOn_iff_continuous_domRestrict.mpr
    ((hc i j).comp (WithTopology.toTopology ⊥)).continuous
  cocycle i j k x hi hj hk := by
    apply WithTopology.ext
    exact c.cocycle i j k x hi hj hk

variable [MulAction G F]

/-- The associated covering uses actual copies with discrete topologies. -/
abbrev DiscreteTotalSpace (hc : c.IsFlat) :=
  (c.discrete hc).TotalSpace (F := DiscreteCopy F)

theorem discrete_isCoveringMap (hc : c.IsFlat) :
    IsCoveringMap ((c.discrete hc).projection (F := DiscreteCopy F)) :=
  (c.discrete hc).isCoveringMap_projection

/-- I.7.28, now applied to the actual discrete companion of a flat datum. -/
theorem discrete_component_covering [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (hc : c.IsFlat) (z : c.DiscreteTotalSpace (F := F) hc) :
    IsCoveringMap (fun w : connectedComponent z ↦ (c.discrete hc).projection (F := DiscreteCopy F) w.1) ∧
      Function.Surjective (fun w : connectedComponent z ↦ (c.discrete hc).projection (F := DiscreteCopy F) w.1) ∧
      ConnectedSpace (connectedComponent z) :=
  ANNS.ConnectedCovering.lemma_7_28 (c.discrete_isCoveringMap hc) z

end Cocycle
end ANNS.CousinData
