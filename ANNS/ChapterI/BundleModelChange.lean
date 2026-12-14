module

public import Mathlib.Topology.VectorBundle.Basic

/-! # Changing the model of a bundle without changing its actual fibers

The total-space types have different phantom model parameters. Their canonical
equivalence transports the topology, and a model homeomorphism transports each
actual trivialization. The constructed fiber bundle has the original fibers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology

namespace ANNS.BundleModelChange

variable {X : Type*} (F G : Type*) (B : X → Type*)

def totalSpaceEquiv : TotalSpace G B ≃ TotalSpace F B where
  toFun p := ⟨p.proj,p.snd⟩
  invFun p := ⟨p.proj,p.snd⟩

variable [TopologicalSpace (TotalSpace F B)]

@[instance_reducible]
def totalSpaceTopology : TopologicalSpace (TotalSpace G B) :=
  TopologicalSpace.induced (totalSpaceEquiv F G B) inferInstance

def totalSpaceHomeomorph :
    letI := totalSpaceTopology F G B
    TotalSpace G B ≃ₜ TotalSpace F B := by
  letI := totalSpaceTopology F G B
  exact {
    toEquiv := totalSpaceEquiv F G B
    continuous_toFun := continuous_induced_dom
    continuous_invFun := by
      apply continuous_induced_rng.mpr
      exact continuous_id }

variable [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace G]
    [∀ x,TopologicalSpace (B x)]

def trivialization (q : F ≃ₜ G) (e : Trivialization F (π F B)) :
    letI := totalSpaceTopology F G B
    Trivialization G (π G B) := by
  letI := totalSpaceTopology F G B
  exact (e.transFiberHomeomorph q).compHomeomorph (totalSpaceHomeomorph F G B)

omit [∀ x,TopologicalSpace (B x)] in
theorem trivialization_apply (q : F ≃ₜ G) (e : Trivialization F (π F B)) (p : TotalSpace G B) :
    letI := totalSpaceTopology F G B
    trivialization F G B q e p=((e ⟨p.proj,p.snd⟩).1,q (e ⟨p.proj,p.snd⟩).2) := rfl

variable [FiberBundle F B]

@[instance_reducible]
def fiberBundle (q : F ≃ₜ G) :
    letI := totalSpaceTopology F G B
    FiberBundle G B := by
  letI := totalSpaceTopology F G B
  exact {
    totalSpaceMk_isInducing' x :=
      (totalSpaceHomeomorph F G B).symm.isInducing.comp (FiberBundle.totalSpaceMk_isInducing F B x)
    trivializationAtlas' := trivialization F G B q '' trivializationAtlas F B
    trivializationAt' x := trivialization F G B q (trivializationAt F B x)
    mem_baseSet_trivializationAt' x := mem_baseSet_trivializationAt F B x
    trivialization_mem_atlas' x := ⟨trivializationAt F B x,trivialization_mem_atlas F B x,rfl⟩ }

end ANNS.BundleModelChange
