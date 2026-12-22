module

public import ANNSUedaBridge.GermAdjust

/-! # ANNS IV.1.39. Local solutions for arbitrary covers and varying coefficient groups. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
attribute [local instance] has_ext

namespace Cycle
variable {Y : Type} [TopologicalSpace Y]
    {E : Y → Type} [∀ p,AddCommGroup (E p)] {I J : Type}
    {P : Coeff E} {U : I → Opens Y} {V : J → Opens Y}
    {A B W : Opens Y}

/-- Local trivialization on W of a cocycle on an arbitrary cover. -/
structure Solution (c : Cycle P U) (W : Opens Y) where
  get : ∀ i,P.group (U i ⊓ W)
  relation : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j) (hp : p ∈ W),
    (get i).val ⟨p,hi,hp⟩ = c.val i j p hi hj + (get j).val ⟨p,hj,hp⟩

theorem covers (c : Cycle P U) (p : Y) : ∃ i,p ∈ U i :=
  Opens.mem_iSup.mp (show p ∈ iSup U by rw [c.total]; trivial)

namespace Solution
variable {c : Cycle P U} (a : Solution c A) (b : Solution c B)

def difference (p : Y) (ha : p ∈ A) (hb : p ∈ B) : E p :=
  let t := c.covers p
  (b.get t.choose).val ⟨p,t.choose_spec,hb⟩ - (a.get t.choose).val ⟨p,t.choose_spec,ha⟩

theorem difference_eq (p : Y) (ha : p ∈ A) (hb : p ∈ B) (i : I) (hi : p ∈ U i) :
    a.difference b p ha hb = (b.get i).val ⟨p,hi,hb⟩ - (a.get i).val ⟨p,hi,ha⟩ := by
  let t := c.covers p
  dsimp only [difference]
  rw [b.relation t.choose i p t.choose_spec hi hb,a.relation t.choose i p t.choose_spec hi ha]
  abel

theorem regular : P.pred (U := A ⊓ B)
    (fun x => a.difference b x.val x.property.1 x.property.2) := by
  apply P.locality
  intro x
  obtain ⟨i,hi⟩ := c.covers x.val
  let T := U i ⊓ (A ⊓ B)
  have ea : T ≤ U i ⊓ A := inf_le_inf_left _ inf_le_left
  have eb : T ≤ U i ⊓ B := inf_le_inf_left _ inf_le_right
  refine ⟨T,⟨hi,x.property⟩,homOfLE inf_le_right,?_⟩
  have h := P.add_mem (P.res (homOfLE eb) _ (b.get i).property)
    (P.neg_mem (P.res (homOfLE ea) _ (a.get i).property))
  convert h using 1
  funext y
  exact (a.difference_eq b y.val y.property.2.1 y.property.2.2 i y.property.1).trans
    (sub_eq_add_neg _ _)

end Solution
end Cycle

end
end ANNS.ChapterIV.GermCohomology
