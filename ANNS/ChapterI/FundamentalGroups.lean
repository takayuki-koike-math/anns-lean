module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected

/-! # Beginning of ANNS I.7: paths and fundamental groups

ANNS concatenates paths in traversal order. mathlib's automorphism-group
multiplication uses the opposite order, so `Pi1` explicitly takes the
multiplicative opposite. This convention is tested by `loopClass_trans`.
Mini-Exercise I.7.1(i--iii) follows Appendix p. 838. Part (iv), the wedge
of two circles, remains separate.
-/

@[expose] public section
noncomputable section
open Set Function

namespace ANNS.AlgebraicTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The ANNS fundamental group, with multiplication in traversal order. -/
abbrev Pi1 (X : Type*) [TopologicalSpace X] (x : X) := (FundamentalGroup X x)ᵐᵒᵖ

/-- The class of an actual based loop. -/
def loopClass {x : X} (p : Path x x) : Pi1 X x :=
  MulOpposite.op (FundamentalGroup.fromPath ⟦p⟧)

/-- Path concatenation has exactly the multiplication order used in ANNS. -/
theorem loopClass_trans {x : X} (p q : Path x x) :
    loopClass (p.trans q) = loopClass p * loopClass q := rfl

theorem loopClass_refl (x : X) : loopClass (Path.refl x) = 1 := rfl

theorem loopClass_symm {x : X} (p : Path x x) : loopClass p.symm = (loopClass p)⁻¹ := rfl

/-- I.7.1(i); mathlib, like ANNS, includes nonemptiness in path connectedness. -/
theorem mini_7_1_i [PathConnectedSpace X] : ConnectedSpace X := inferInstance

/-- I.7.1(ii). -/
theorem mini_7_1_ii [LocallyPathConnectedSpace X] [ConnectedSpace X] :
    PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace

/-- I.7.1(iii), with a specified path implementing the change of base point. -/
def changeBasepoint {x y : X} (p : Path x y) : Pi1 X x ≃* Pi1 X y :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath p).op

/-- I.7.1(iii), existence of an isomorphism between any two base points. -/
def mini_7_1_iii [PathConnectedSpace X] (x y : X) : Pi1 X x ≃* Pi1 X y :=
  changeBasepoint (PathConnectedSpace.somePath x y)

/-- The homomorphism induced by a continuous map, in the ANNS convention. -/
def induced (f : C(X, Y)) (x : X) : Pi1 X x →* Pi1 Y (f x) :=
  (FundamentalGroup.map f x).op

/-- The induced homomorphism acts by composition on actual loop representatives. -/
theorem induced_loopClass (f : C(X, Y)) {x : X} (p : Path x x) :
    induced f x (loopClass p) = loopClass (p.map f.continuous) := rfl

end ANNS.AlgebraicTopology
