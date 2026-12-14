module

public import ANNS.ChapterI.MonoForget

/-! # Locally constant gauges induce the same map with either fiber topology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData



namespace Flat

open AlgebraicTopology
variable {X G ι κ : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (c : Cocycle ι X G) (d : Cocycle κ X G) (hc : c.IsFlat) (hd : d.IsFlat)

variable {α : Type*} (D : Change c d α)

def discreteChange (h : LocallyConstant c d D) : Change (c.discrete hc) (d.discrete hd) α where
  W := D.W
  opened := D.opened
  cover := D.cover
  l := D.l
  r := D.r
  left := D.left
  right := D.right
  ψ a x := WithTopology.toTopology ⊥ (D.ψ a x)
  cont a := continuousOn_iff_continuous_domRestrict.mpr
    ((h a).comp (WithTopology.toTopology ⊥)).continuous

theorem compatible_discrete (h : LocallyConstant c d D) (hD : D.Compatible) :
    (discreteChange c d hc hd D h).Compatible := by
  intro a b x ha hb
  apply WithTopology.ext
  exact hD a b x ha hb

end Flat

namespace Atlas

variable {X G F ι κ α E E' : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [TopologicalSpace E]
  [TopologicalSpace E'] {p : E → X} {q : E' → X}
  [IsTopologicalGroup G] [ContinuousSMul G F] (A : Atlas ι X E G F p) (B : Atlas κ X E' G F q)
  (hc : A.cocycle.IsFlat) (hd : B.cocycle.IsFlat)

theorem onDiscrete_ofChange (D : Change A.cocycle B.cocycle α) (hD : D.Compatible)
    (h : Flat.LocallyConstant _ _ D) :
    A.onDiscrete B hc hd (A.ofChange B D hD) =
      ((Flat.discreteChange _ _ hc hd D h).glue
        (F := DiscreteCopy F) (Flat.compatible_discrete _ _ hc hd D h hD)).toEquiv := by
  let D' := Flat.discreteChange _ _ hc hd D h
  let h' := Flat.compatible_discrete _ _ hc hd D h hD
  apply Equiv.ext
  intro z
  obtain ⟨⟨a,⟨x,v⟩⟩,rfl⟩ := D'.source.gluingMap_surjective z
  exact (A.onDiscrete_lift B hc hd _ D (A.actsBy_ofChange B D hD) a x x.property
    (WithTopology.ofTopology v)).trans (D'.glue_lift h' a x x.property v).symm

theorem flatIsomorphic_of_change (D : Change A.cocycle B.cocycle α) (hD : D.Compatible)
    (h : Flat.LocallyConstant _ _ D) : A.FlatIsomorphic B hc hd := by
  refine ⟨A.ofChange B D hD,A.ofChange_over B D hD,⟨D.pointCover,
    A.actsBy_pointCover B (A.actsBy_ofChange B D hD)⟩,?_⟩
  rw [A.onDiscrete_ofChange B hc hd D hD h]
  exact Homeomorph.continuous _

theorem flatIsomorphic_of_conjugate [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {x : X} (i : ι) (j : κ) (hi : x ∈ A.cocycle.U i) (hj : x ∈ B.cocycle.U j)
    (h : Flat.Conjugate (A.cocycle.flatMonodromy (F := F) hc i hi)
      (B.cocycle.flatMonodromy (F := F) hd j hj)) : A.FlatIsomorphic B hc hd := by
  rw [Flat.regular _ _ F i hi,Flat.regular _ _ F j hj] at h
  obtain ⟨D,hD,h⟩ := Flat.gauge_of_conjugate _ _ hc hd i j hi hj h
  exact A.flatIsomorphic_of_change B hc hd D hD h

end Atlas

end ANNS.CousinData
