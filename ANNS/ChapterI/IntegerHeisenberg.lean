module

public import ANNS.ChapterI.CircleWinding

/-! # A noncommutative lattice acting by affine transformations
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace

namespace ANNS.AlgebraicTopology.Heisenberg

abbrev Space := ℝ × ℝ × ℝ

def shift (a b c : ℤ) : Space ≃ₜ Space where
  toFun u := (u.1+a, u.2.1+b, u.2.2+c+a*u.2.1)
  invFun u := (u.1-a, u.2.1-b, u.2.2-c-a*(u.2.1-b))
  left_inv := by rintro ⟨x,y,z⟩; ext <;> simp; ring
  right_inv := by rintro ⟨x,y,z⟩; ext <;> simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shift_mul (a b c d e f : ℤ) :
    shift a b c * shift d e f = shift (a+d) (b+e) (c+f+a*e) := by
  ext u <;> simp [Homeomorph.mul_apply,shift] <;> ring

theorem shift_inv (a b c : ℤ) :
    (shift a b c)⁻¹ = shift (-a) (-b) (a*b-c) := by
  ext u <;> simp [Homeomorph.inv_apply,shift] <;> ring

theorem shift_zero : shift 0 0 0 = 1 := by
  ext u <;> simp [shift]

def lattice : Subgroup (Space ≃ₜ Space) where
  carrier := {g | ∃ a b c : ℤ, g = shift a b c}
  one_mem' := ⟨0,0,0,shift_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
    exact ⟨_,_,_,shift_mul a b c d e f⟩
  inv_mem' := by
    rintro _ ⟨a,b,c,rfl⟩
    exact ⟨_,_,_,shift_inv a b c⟩

def translate (a b c : ℤ) : lattice := ⟨shift a b c,a,b,c,rfl⟩

theorem noncommuting :
    translate 1 0 0 * translate 0 1 0 ≠ translate 0 1 0 * translate 1 0 0 := by
  intro h
  have hh := congrArg (fun g : lattice ↦ (g.val 0).2.2) h
  norm_num [translate,Homeomorph.mul_apply,shift] at hh

end ANNS.AlgebraicTopology.Heisenberg
