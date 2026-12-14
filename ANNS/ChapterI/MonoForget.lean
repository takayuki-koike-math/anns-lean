module

public import ANNS.ChapterI.MonoParallel

/-! # ANNS I.7.31 — the actual underlying map on the discrete-fiber coverings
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

namespace ANNS.CousinData.Atlas

variable {X G F ι κ α E E' : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [TopologicalSpace E]
  [TopologicalSpace E'] {p : E → X} {q : E' → X}
  [ContinuousSMul G F] (A : Atlas ι X E G F p) (B : Atlas κ X E' G F q)
  (hc : A.cocycle.IsFlat) (hd : B.cocycle.IsFlat)

/-- The underlying set is unchanged when the fiber topology becomes discrete. -/
def forgetDiscrete :
    A.cocycle.DiscreteTotalSpace (F := F) hc ≃ E :=
  Equiv.trans (show A.cocycle.DiscreteTotalSpace (F := F) hc ≃
      A.cocycle.TotalSpace (F := F) from
    { toFun := fun z ↦ ⟨z.1,WithTopology.ofTopology z.2⟩
      invFun := fun z ↦ ⟨z.1,WithTopology.toTopology ⊥ z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) A.reconstructedHomeomorph.toEquiv

theorem forgetDiscrete_lift (i : ι) (x : X) (hi : x ∈ A.cocycle.U i) (v : F) :
    A.forgetDiscrete hc ((A.cocycle.discrete hc).chartLift i (⟨x,hi⟩,
      (WithTopology.toTopology ⊥ v : DiscreteCopy F))) =
    A.chartLift i (⟨x,hi⟩,v) := A.reconstruction_lift _ _ _ _

theorem forgetDiscrete_over (z : A.cocycle.DiscreteTotalSpace (F := F) hc) :
    p (A.forgetDiscrete hc z) = (A.cocycle.discrete hc).projection z :=
  A.reconstructedHomeomorph_projection ⟨z.1,WithTopology.ofTopology z.2⟩

def onDiscrete (f : E ≃ₜ E') :
    A.cocycle.DiscreteTotalSpace (F := F) hc ≃ B.cocycle.DiscreteTotalSpace (F := F) hd :=
  (A.forgetDiscrete hc).trans (f.toEquiv.trans (B.forgetDiscrete hd).symm)

theorem onDiscrete_lift (f : E ≃ₜ E') (D : Change A.cocycle B.cocycle α)
    (h : A.ActsBy B f D) (a : α) (x : X) (hx : x ∈ D.W a) (v : F) :
    A.onDiscrete B hc hd f ((A.cocycle.discrete hc).chartLift (D.l a)
      (⟨x,D.left a hx⟩,(WithTopology.toTopology ⊥ v : DiscreteCopy F))) =
    (B.cocycle.discrete hd).chartLift (D.r a)
      (⟨x,D.right a hx⟩,(WithTopology.toTopology ⊥ (D.ψ a x • v) : DiscreteCopy F)) := by
  apply (B.forgetDiscrete hd).injective
  simp only [onDiscrete,Equiv.trans_apply,Equiv.apply_symm_apply,Homeomorph.coe_toEquiv,
    A.forgetDiscrete_lift,B.forgetDiscrete_lift]
  exact h a x hx v

/-- A homeomorphism over X preserving the G-structures, with continuous
induced map on the two discrete-fiber coverings (ANNS p.102). -/
def FlatIsomorphic : Prop :=
  ∃ f : E ≃ₜ E', (∀ z, q (f z) = p z) ∧
    (∃ D : Change A.cocycle B.cocycle X, A.ActsBy B f D) ∧
    Continuous (A.onDiscrete B hc hd f)

end ANNS.CousinData.Atlas
