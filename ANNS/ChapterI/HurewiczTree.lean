module

public import ANNS.ChapterI.HurewiczCycles

/-! # Closing paths at a base point and abelianizing
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.AlgebraicTopology.Hurewicz

variable {X : Type u} [TopologicalSpace X] {x y z : X}



abbrev Ab (o : X) := Additive (Group.Abelianization (Pi1 X o))

def mark {o : X} (g : Pi1 X o) : Ab o := Additive.ofMul (Group.Abelianization.of g)

theorem mark_mul {o : X} (g h : Pi1 X o) : mark (g*h) = mark g + mark h :=
  congrArg Additive.ofMul (map_mul Group.Abelianization.of g h)

theorem mark_inv {o : X} (g : Pi1 X o) : mark g⁻¹ = -mark g :=
  congrArg Additive.ofMul (map_inv Group.Abelianization.of g)

variable [PathConnectedSpace X] (o : X)

def tree (x : X) := PathConnectedSpace.somePath o x

def based (p : Path x y) := ((tree o x).trans p).trans (tree o y).symm

def label (p : Path x y) : Ab o := mark (loopClass (based o p))

theorem label_eq {x' y' : X} (p : Path x y) (q : Path x' y')
    (he : ∀ t,p t=q t) : label o p = label o q := by
  have hx : x=x' := by simpa using he 0
  have hy : y=y' := by simpa using he 1
  subst x' y'
  rw [show p=q by ext t; exact he t]

theorem label_loop (p : Path o o) : label o p = mark (loopClass p) := by
  unfold label based
  rw [loopClass_trans, loopClass_trans,loopClass_symm, mark_mul,mark_mul,mark_inv]
  abel

theorem label_homotopic {p q : Path x y} (h : p.Homotopic q) :
    label o p = label o q := by
  have he : (based o p).Homotopic (based o q) :=
    ((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)
  exact congrArg (fun a : Path.Homotopic.Quotient o o ↦
    mark (MulOpposite.op (FundamentalGroup.fromPath a))) (Quotient.sound he)

theorem label_trans (p : Path x y) (q : Path y z) :
    label o (p.trans q) = label o p + label o q := by
  unfold label
  rw [← mark_mul, ← loopClass_trans]
  apply congrArg mark
  apply congrArg (fun a : Path.Homotopic.Quotient o o ↦ MulOpposite.op (FundamentalGroup.fromPath a))
    (a₁ := .mk (based o (p.trans q))) (a₂ := .mk ((based o p).trans (based o q)))
  change (((Path.Homotopic.Quotient.mk (tree o x)).trans
      ((Path.Homotopic.Quotient.mk p).trans (.mk q))).trans
        (Path.Homotopic.Quotient.mk (tree o z)).symm) =
      (((Path.Homotopic.Quotient.mk (tree o x)).trans (.mk p)).trans
        (Path.Homotopic.Quotient.mk (tree o y)).symm).trans
          (((Path.Homotopic.Quotient.mk (tree o y)).trans (.mk q)).trans
            (Path.Homotopic.Quotient.mk (tree o z)).symm)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (tree o y)).symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

theorem label_refl (x : X) : label o (Path.refl x) = 0 := by
  have he := label_trans o (Path.refl x) (Path.refl x)
  rw [label_homotopic o (Path.Homotopic.trans_refl _)] at he
  exact (add_eq_left.mp he.symm)

end ANNS.AlgebraicTopology.Hurewicz
