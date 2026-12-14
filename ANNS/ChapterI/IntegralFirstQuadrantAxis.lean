module

public import ANNS.ChapterI.IntegralFirstQuadrantEdge

/-! # The total-complex edge is its actual kernel at one bidegree -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.Integral.FirstQuadrant.Diagram

variable {C : ℕ → ℕ → Type*} [∀ p q,AddCommGroup (C p q)]
    (K : Diagram C)

theorem single_edge (m : ℕ) (x : (K.vertical m 0).ker) : single C m 0 x.val ∈ K.edge.space m := by
  refine ⟨?_,?_,?_⟩
  · have H := single_diagonal C m 0 x.val
    simpa using H
  · intro p q
    by_cases hp : p=m
    · subst p; exact single_right C m (by omega) x.val
    · exact single_left C hp 0 (q+1) x.val
  · change K.v (single C m 0 x.val)=0
    rw [K.v_single,x.property]
    classical
    simp [single]

theorem edge_value_closed (m : ℕ) (x : K.edge.space m) : K.vertical m 0 (x.val m 0)=0 :=
  congrArg (fun y : Ambient C ↦ y m 1) x.property.2.2

theorem edge_single_value (m : ℕ) (x : K.edge.space m) : single C m 0 (x.val m 0)=x.val := by
  funext p q
  cases q with
  | zero =>
    by_cases hp : p=m
    · subst p; exact single_same C m 0 _
    · rw [single_left C hp 0 0,x.property.1 p 0 (by omega)]
  | succ q =>
    rw [x.property.2.1 p q]
    by_cases hp : p=m
    · subst p; exact single_right C m (by omega) _
    · exact single_left C hp 0 (q+1) _

def edgeSpaceEquiv (m : ℕ) : K.edge.space m ≃ₗ[ℤ] (K.vertical m 0).ker where
  toFun x := ⟨x.val m 0,K.edge_value_closed m x⟩
  invFun x := ⟨single C m 0 x.val,K.single_edge m x⟩
  left_inv x := Subtype.ext (K.edge_single_value m x)
  right_inv x := Subtype.ext (single_same C m 0 x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem d_edgeSingle (m : ℕ) (x : (K.vertical m 0).ker) :
    K.d ((K.edgeSpaceEquiv m).symm x).val=single C (m+1) 0 (K.horizontal m 0 x.val) := by
  change K.d (single C m 0 x.val)=_
  rw [K.d_single,x.property]
  classical
  simp [single]

theorem edge_negative (m : ℤ) (hm : m<0) : K.edge.space m=⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  funext p q
  exact hx.1 p q (by omega)

end ANNS.Integral.FirstQuadrant.Diagram
