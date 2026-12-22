module

public import ANNSUedaBridge.AdicMapLimit

/-! # ANNS IV.2.20. Algebraic division by a transverse parameter with a section -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

/-- A split restriction with division of the remainder by a regular parameter. -/
structure SplitParameter (A S : Type) [CommRing A] [CommRing S] where
  base : A →+* S
  lift : S →+* A
  w : A
  div : A → A
  split : ∀ a, base (lift a) = a
  vanishes : base w = 0
  cancel : ∀ {a b}, w * a = w * b → a = b
  equation : ∀ a, w * div a = a - lift (base a)

open scoped Classical
namespace SplitParameter
variable {A S : Type} [CommRing A] [CommRing S] (P : SplitParameter A S)

theorem expansion (a : A) : a = P.lift (P.base a) + P.w * P.div a := by
  rw [P.equation,add_sub_cancel]

theorem div_lift (s : S) : P.div (P.lift s) = 0 := by
  apply P.cancel
  rw [P.equation,P.split,sub_self,mul_zero]

theorem div_w (x : A) : P.div (P.w * x) = x := by
  apply P.cancel
  rw [P.equation,map_mul,P.vanishes,zero_mul,map_zero,sub_zero]

theorem div_add (a b : A) : P.div (a+b) = P.div a + P.div b := by
  apply P.cancel
  rw [P.equation,map_add,map_add,mul_add,P.equation,P.equation]
  ring

theorem div_smul (s : S) (b : A) : P.div (P.lift s * b) = P.lift s * P.div b := by
  apply P.cancel
  rw [P.equation,map_mul,P.split,map_mul,mul_left_comm P.w,P.equation]
  ring

theorem div_mul (a b : A) : P.div (a*b) = P.div a * b + P.lift (P.base a) * P.div b := by
  apply P.cancel
  rw [P.equation,map_mul,map_mul,mul_add,← mul_assoc,P.equation,
    mul_left_comm P.w,P.equation]
  ring

end SplitParameter
end
end ANNS.ChapterIV.JetTopology
