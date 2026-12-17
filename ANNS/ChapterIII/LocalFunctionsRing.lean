module

public import ANNS.ChapterIII.ValuedForms

/-! # ANNS III.2.19. The scalar algebra of a coordinate open, including the empty open. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

def oneScalar (U : Opens (H n)) : Scalar U := ofSmooth (fun _ ↦ 1) contDiffOn_const

theorem one_value (hx : x ∈ U) : (oneScalar U).val x = 1 :=
  (ofSmooth_eq _ _ hx).eq_of_nhds

scoped instance ringScalar : CommRing (Scalar U) where
  mul a b := byScalar a b
  one := oneScalar U
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := Subtype.ext (mul_comm a.val b.val)
  one_mul a := scalar_ext fun z hx ↦ by
    change (oneScalar U).val z * a.val z = _
    rw [one_value hx,one_mul]
  mul_one a := scalar_ext fun z hx ↦ by
    change a.val z * (oneScalar U).val z = _
    rw [one_value hx,mul_one]
  left_distrib _ _ _ := Subtype.ext (mul_add _ _ _)
  right_distrib _ _ _ := Subtype.ext (add_mul _ _ _)
  mul_zero a := Subtype.ext (mul_zero a.val)
  zero_mul a := Subtype.ext (zero_mul a.val)

scoped instance algScalar : Algebra ℂ (Scalar U) := Algebra.ofModule
  (fun c a b ↦ Subtype.ext (smul_mul_assoc c a.val b.val))
  (fun c a b ↦ Subtype.ext (mul_smul_comm c a.val b.val))

def atPoint (x : U) : Scalar U →ₐ[ℂ] ℂ where
  toFun a := a.val x
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := one_value x.property
  map_zero' := rfl
  commutes' c := by
    change c * (oneScalar U).val x = c
    rw [one_value x.property,mul_one]

theorem partial_mul (a b : Scalar U) (t : Side) (i : Fin n) :
    partialOp (direction U) t i (a*b) =
      partialOp (direction U) t i a * b + a * partialOp (direction U) t i b :=
  partial_byScalar a b t i

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
