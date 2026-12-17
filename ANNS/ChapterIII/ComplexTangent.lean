module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # ANNS III.1.1. Complexifying the real tangent frame and the two eigenspaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.ComplexTangent

open Complex
open scoped ComplexConjugate Classical

variable {n : ℕ}

abbrev H (n : ℕ) := Fin n → ℂ
abbrev TC (n : ℕ) := H n × H n

/-- The complexified frame is ordered by the real x and y directions. -/
def J (n : ℕ) : Module.End ℂ (TC n) where
  toFun t := (-t.2,t.1)
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp

def T10 (n : ℕ) := Module.End.eigenspace (J n) I
def T01 (n : ℕ) := Module.End.eigenspace (J n) (-I)

def realIn (v : H n) : TC n :=
  (fun j ↦ ((v j).re : ℂ),fun j ↦ ((v j).im : ℂ))

def bar (w : TC n) : TC n := (conj w.1, conj w.2)

theorem J_sq (t : TC n) : J n (J n t) = -t := by
  change (-t.1,-t.2) = _
  rfl

theorem J_realIn (v : H n) : J n (realIn v) = realIn (I • v) := by
  ext j <;> simp [J,realIn]

theorem mem_T10 {w : TC n} : w ∈ T10 n ↔ w.2 = -I • w.1 := by
  rw [T10,Module.End.mem_eigenspace_iff]
  change (-w.2,w.1) = (I • w.1,I • w.2) ↔ _
  rw [Prod.mk.injEq,neg_eq_iff_eq_neg,neg_smul]
  refine ⟨And.left,fun h ↦ ⟨h,?_⟩⟩
  rw [h,smul_neg,smul_smul,I_mul_I,neg_one_smul,neg_neg]

theorem mem_T01 {w : TC n} : w ∈ T01 n ↔ w.2 = I • w.1 := by
  rw [T01,Module.End.mem_eigenspace_iff]
  change (-w.2,w.1) = (-I • w.1,-I • w.2) ↔ _
  simp only [Prod.mk.injEq,neg_smul,neg_inj]
  refine ⟨And.left,fun h ↦ ⟨h,?_⟩⟩
  rw [h,smul_smul,I_mul_I,neg_one_smul,neg_neg]

def lift10 (v : H n) : TC n := (v,-I • v)
def lift01 (v : H n) : TC n := (v,I • v)

def to10 (n : ℕ) : H n ≃L[ℂ] T10 n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ ⟨lift10 v,mem_T10.mpr rfl⟩
      invFun := fun w ↦ w.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ Subtype.ext (Prod.ext rfl (mem_T10.mp w.property).symm)
      map_add' := fun v w ↦ Subtype.ext (Prod.ext rfl (smul_add (-I) v w))
      map_smul' := fun c v ↦ Subtype.ext (Prod.ext rfl (smul_comm (-I) c v)) }

def to01 (n : ℕ) : H n ≃L[ℂ] T01 n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ ⟨lift01 v,mem_T01.mpr rfl⟩
      invFun := fun w ↦ w.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ Subtype.ext (Prod.ext rfl (mem_T01.mp w.property).symm)
      map_add' := fun v w ↦ Subtype.ext (Prod.ext rfl (smul_add I v w))
      map_smul' := fun c v ↦ Subtype.ext (Prod.ext rfl (smul_comm I c v)) }

end ANNS.ChapterIII.ComplexTangent
