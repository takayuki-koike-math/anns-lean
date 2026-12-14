module

public import ANNS.ChapterI.GaugeReduction
public import ANNS.ChapterI.FaithfulTransport
public import ANNS.ChapterI.MonodromyNaturality

/-! # I.7.31 — the locally constant bundle of changes of frame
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

namespace ANNS.CousinData.Flat

open AlgebraicTopology
variable {X G ι κ : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (c : Cocycle ι X G) (d : Cocycle κ X G) (hc : c.IsFlat) (hd : d.IsFlat)

def twist (a b : G) : Equiv.Perm G where
  toFun v := b * v * a⁻¹
  invFun v := b⁻¹ * v * a
  left_inv _ := by group
  right_inv _ := by group

omit [TopologicalSpace G] in
theorem twist_mul (a b a' b' : G) :
    twist a b * twist a' b' = twist (a*a') (b*b') := by
  ext v
  rw [Equiv.Perm.mul_apply]
  change b * (b' * v * a'⁻¹) * a⁻¹ = b*b' * v * (a*a')⁻¹
  group

def joint (p : ι × κ) : Set X := c.U p.1 ∩ d.U p.2

def factor (p q : ι × κ) (x : X) :=
  twist (c.transition p.1 q.1 x) (d.transition p.2 q.2 x)

include hc hd in
theorem local_factor (p q : ι × κ) :
    IsLocallyConstant (fun x : ↥(joint c d p ∩ joint c d q) ↦ factor c d p q x) := by
  let W := joint c d p ∩ joint c d q
  have h₁ : IsLocallyConstant (fun x : W ↦ c.transition p.1 q.1 x) := by
    let f : W → ↥(c.U p.1 ∩ c.U q.1) := fun x ↦ ⟨x, x.property.1.1,x.property.2.1⟩
    have hf : Continuous f := continuous_subtypeVal.subtype_mk _
    exact fun S ↦ (hc p.1 q.1 S).preimage hf
  have h₂ : IsLocallyConstant (fun x : W ↦ d.transition p.2 q.2 x) := by
    let f : W → ↥(d.U p.2 ∩ d.U q.2) := fun x ↦ ⟨x, x.property.1.2,x.property.2.2⟩
    have hf : Continuous f := continuous_subtypeVal.subtype_mk _
    exact fun S ↦ (hd p.2 q.2 S).preimage hf
  exact (h₁.prodMk h₂).comp (fun z ↦ twist z.1 z.2)

scoped instance permTopology (G : Type*) : TopologicalSpace (Equiv.Perm G) := ⊥

def twisted : Cocycle (ι × κ) X (Equiv.Perm G) where
  U := joint c d
  isOpen_U p := (c.isOpen_U p.1).inter (d.isOpen_U p.2)
  cover x := ⟨⟨(c.cover x).choose,(d.cover x).choose⟩,
    (c.cover x).choose_spec,(d.cover x).choose_spec⟩
  transition := factor c d
  continuousOn_transition p q :=
    continuousOn_iff_continuous_domRestrict.mpr (local_factor c d hc hd p q).continuous
  cocycle p q t x hp hq ht := by
    unfold factor
    rw [twist_mul,c.cocycle _ _ _ x hp.1 hq.1 ht.1,d.cocycle _ _ _ x hp.2 hq.2 ht.2]

theorem twisted_flat : (twisted c d hc hd).IsFlat := local_factor c d hc hd

end ANNS.CousinData.Flat
