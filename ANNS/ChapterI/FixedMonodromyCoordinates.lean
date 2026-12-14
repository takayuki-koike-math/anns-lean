module

public import ANNS.ChapterI.FixedCoveringSection

/-! # I.8.68. Flat coordinates from a monodromy fixed point -/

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


/-- Locally constant local fiber coordinates with the actual flat gluing law. -/
structure ParallelValues (F : Type*) [MulAction G F] where
  val : ι → X → F
  locally : ∀ i, IsLocallyConstant (fun x : c.U i ↦ val i x)
  change : ∀ i j x,x ∈ c.U i → x ∈ c.U j → val i x=c.transition i j x • val j x

theorem discrete_values [TopologicalSpace F] [ContinuousSMul G F] [DiscreteTopology F]
    [FaithfulSMul G F] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {x : X} (i : ι) (hi : x ∈ c.U i) (v : F)
    (hv : ∀ a : FundamentalGroup X x, c.monodromyRepresentation (F := F) i hi a • v=v) :
    ∃ w : c.ParallelValues F,w.val i x=v := by
  let e := c.fiberCoordinate (F := F) i hi
  let z := e.symm v
  have h : ∀ a : FundamentalGroup X x, c.isCoveringMap_projection.monodromy a.asHom z=z := by
    intro a
    apply e.injective
    rw [show e z=v from e.apply_symm_apply _]
    exact (c.monodromyRepresentation_transport i hi a z).trans
      ((congrArg (c.monodromyRepresentation (F := F) i hi a • ·) (e.apply_symm_apply v)).trans (hv a))
  obtain ⟨s,⟨hx,hs⟩,_⟩ := MonodromySection.fixed_section c.isCoveringMap_projection z h
  have he (y : X) : c.projection (s y)=y := congrFun hs y
  let w (j : ι) (y : X) := (c.localTrivialization j (s y)).2
  refine ⟨⟨w,?_,?_⟩,?_⟩
  · intro j
    have hc : ContinuousOn (w j) (c.U j) :=
      ((c.localTrivialization j).continuousOn.comp s.continuous.continuousOn
        (fun y hy ↦ (c.localTrivialization j).mem_source.mpr (by rwa [he]))).snd
    exact (IsLocallyConstant.iff_continuous _).mpr (continuousOn_iff_continuous_domRestrict.mp hc)
  · intro j k y hj hk
    have ht := c.coordinate_change j k (s y) (by rwa [he]) (by rwa [he])
    rw [he] at ht
    exact ht
  · change (c.localTrivialization i (s x)).2=v
    rw [hx]
    exact e.apply_symm_apply v

theorem parallelValues_of_fixed (hc : c.IsFlat) [FaithfulSMul G F] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {x : X} (i : ι) (hi : x ∈ c.U i) (v : F)
    (hv : ∀ a,c.flatMonodromy (F := F) hc i hi a • v=v) :
    ∃ w : c.ParallelValues F,w.val i x=v := by
  obtain ⟨w,hw⟩ := (c.discrete hc).discrete_values i hi (WithTopology.toTopology ⊥ v)
    (fun a ↦ WithTopology.ext (hv (MulOpposite.op (MulOpposite.op a))))
  exact ⟨⟨fun j y ↦ (w.val j y).ofTopology,fun j ↦ (w.locally j).comp WithTopology.ofTopology,
    fun j k y hj hk ↦ congrArg WithTopology.ofTopology (w.change j k y hj hk)⟩,
    congrArg WithTopology.ofTopology hw⟩

end ANNS.CousinData.Cocycle
