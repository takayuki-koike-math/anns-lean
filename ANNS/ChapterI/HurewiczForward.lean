module

public import ANNS.ChapterI.HurewiczCycles

/-! # The Hurewicz homomorphism with no connectedness assumption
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

def send (x : X) : Pi1 X x → H X := fun a ↦
  Quotient.lift (fun p : Path x x ↦ loopHomology p)
    (fun _ _ h ↦ forget_injective (edge_homotopic h)) (FundamentalGroup.toPath a.unop)

theorem send_loop (p : Path x x) : send x (loopClass p) = loopHomology p := rfl

def toCyclesMod (x : X) : Pi1 X x →* Multiplicative (H X) where
  toFun a := .ofAdd (send x a)
  map_one' := congrArg Multiplicative.ofAdd (show send x 1 = 0 by
    apply forget_injective
    rw [← loopClass_refl,send_loop,forget_loop,map_zero]
    exact edge_null (Path.Homotopic.refl _))
  map_mul' a b := by
    obtain ⟨p,rfl⟩ := loop_surjective x a
    obtain ⟨q,rfl⟩ := loop_surjective x b
    apply congrArg Multiplicative.ofAdd (a₁ := send x (loopClass p * loopClass q))
      (a₂ := send x (loopClass p) + send x (loopClass q))
    apply forget_injective
    rw [← loopClass_trans,send_loop,send_loop,send_loop,map_add,
      forget_loop,forget_loop,forget_loop,edge_trans]

/-- The canonical homomorphism to actual integral singular homology. -/
def map (x : X) : Pi1 X x →* Multiplicative (IntegralSingularHomology X 1) where
  toFun a := .ofAdd ((homology X).symm (toCyclesMod x a).toAdd)
  map_one' := by rw [map_one]; exact congrArg Multiplicative.ofAdd (map_zero (homology X).symm)
  map_mul' a b := by
    rw [map_mul]
    exact congrArg Multiplicative.ofAdd
      (map_add (homology X).symm (toCyclesMod x a).toAdd (toCyclesMod x b).toAdd)

theorem map_loop (p : Path x x) :
    homology X (map x (loopClass p)).toAdd = loopHomology p :=
  LinearEquiv.apply_symm_apply (homology X) _

end ANNS.AlgebraicTopology.Hurewicz
