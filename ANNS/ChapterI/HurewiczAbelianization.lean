module

public import ANNS.ChapterI.HurewiczInverse

/-! # ANNS I.7.12 — the degree-one integral Hurewicz theorem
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

variable [PathConnectedSpace X] (o : X)

theorem decode_encode (g : Ab o) : decode o (forget X (encode o g)) = g := by
  obtain ⟨a,ha⟩ := Group.Abelianization.surjective_of (Pi1 X o) g.toMul
  obtain ⟨p,rfl⟩ := loop_surjective o a
  rw [← show mark (loopClass p) = g from congrArg Additive.ofMul ha]
  rw [encode_mark,send_loop,forget_loop,decode_edge,label_loop]

theorem encode_decode (a : H X) : encode o (decode o (forget X a)) = a := by
  obtain ⟨c,rfl⟩ := (Boundaries X).mkQ_surjective a
  apply forget_injective
  change forget X (encode o (decode o (reduce X c.val))) = reduce X c.val
  rw [correction_eq,show d X 0 c.val = 0 from c.property,map_zero,sub_zero]

omit [PathConnectedSpace X] in
theorem lift_apply (g : Group.Abelianization (Pi1 X o)) :
    Group.Abelianization.lift (map o) g =
      Multiplicative.ofAdd ((homology X).symm (encode o (Additive.ofMul g))) := by
  obtain ⟨a,rfl⟩ := Group.Abelianization.surjective_of _ g
  rfl

/-- The natural map on abelianizations is an isomorphism. -/
def abelianizationEquiv : Group.Abelianization (Pi1 X o) ≃*
    Multiplicative (IntegralSingularHomology X 1) where
  toFun := Group.Abelianization.lift (map o)
  invFun a := (decode o (forget X (homology X a.toAdd))).toMul
  left_inv := by
    intro g
    rw [lift_apply]
    change (decode o (forget X
      (homology X ((homology X).symm (encode o (Additive.ofMul g)))))).toMul = g
    rw [LinearEquiv.apply_symm_apply,decode_encode]
    rfl
  right_inv := by
    intro a
    rw [lift_apply]
    change Multiplicative.ofAdd ((homology X).symm
      (encode o (decode o (forget X (homology X a.toAdd))))) = a
    rw [encode_decode,LinearEquiv.symm_apply_apply]
    rfl
  map_mul' := map_mul _

theorem abelianizationEquiv_of (g : Pi1 X o) :
    abelianizationEquiv o (Group.Abelianization.of g) = map o g := rfl

theorem map_surjective : Surjective (map o) :=
  (abelianizationEquiv o).surjective.comp (Group.Abelianization.surjective_of _)

theorem map_ker : (map o).ker = commutator (Pi1 X o) := by
  rw [← Group.Abelianization.ker_of]
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← abelianizationEquiv_of,
    map_eq_one_iff _ (abelianizationEquiv o).injective]

end ANNS.AlgebraicTopology.Hurewicz
