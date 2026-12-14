module

public import ANNS.Foundations
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Appendix A.1: an explicit first-quadrant total complex

The vertical differential includes the total-complex sign, so the two
directions anticommute. Homogeneous cochains are actual finite diagonals
inside the product of the entries. Using integer total degree also treats
the zero-degree boundary without a special predecessor convention.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.FirstQuadrant

variable (C : ℕ → ℕ → Type*) [∀ p q,AddCommGroup (C p q)] [∀ p q,Module ℂ (C p q)]

structure Diagram where
  horizontal : ∀ p q,C p q →ₗ[ℂ] C (p+1) q
  vertical : ∀ p q,C p q →ₗ[ℂ] C p (q+1)
  horizontal_square : ∀ p q x,horizontal (p+1) q (horizontal p q x)=0
  vertical_square : ∀ p q x,vertical p (q+1) (vertical p q x)=0
  anticommute : ∀ p q x,horizontal p (q+1) (vertical p q x)+vertical (p+1) q (horizontal p q x)=0

abbrev Ambient := ∀ p q,C p q

def diagonal (m : ℤ) : Submodule ℂ (Ambient C) where
  carrier := {x | ∀ p q : ℕ,(p : ℤ)+q ≠ m → x p q=0}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' {x y} hx hy := by intro p q hpq; change x p q+y p q=0; rw [hx p q hpq,hy p q hpq,add_zero]
  smul_mem' z x hx := by intro p q hpq; change z • x p q=0; rw [hx p q hpq,smul_zero]

def single (p q : ℕ) (x : C p q) : Ambient C := by
  classical
  exact Pi.single p (Pi.single q x)

omit [∀ p q,Module ℂ (C p q)] in
@[simp] theorem single_same (p q : ℕ) (x : C p q) : single C p q x p q=x := by
  classical
  simp [single]

omit [∀ p q,Module ℂ (C p q)] in
theorem single_left {p i : ℕ} (h : i ≠ p) (q j : ℕ) (x : C p q) : single C p q x i j=0 := by
  classical
  simp [single,h]

omit [∀ p q,Module ℂ (C p q)] in
theorem single_right (p : ℕ) {q j : ℕ} (h : j ≠ q) (x : C p q) : single C p q x p j=0 := by
  classical
  simp [single,h]

theorem single_diagonal (p q : ℕ) (x : C p q) : single C p q x ∈ diagonal C ((p : ℤ)+q) := by
  intro i j hij
  by_cases hi : i=p
  · subst i
    exact single_right C p (by omega) x
  · exact single_left C hi q j x

namespace Diagram
variable {C} (K : Diagram C)

def h : Ambient C →ₗ[ℂ] Ambient C where
  toFun x p q := match p with | 0 => 0 | k+1 => K.horizontal k q (x k q)
  map_add' x y := by funext p q; cases p <;> simp
  map_smul' z x := by funext p q; cases p <;> simp

def v : Ambient C →ₗ[ℂ] Ambient C where
  toFun x p q := match q with | 0 => 0 | k+1 => K.vertical p k (x p k)
  map_add' x y := by funext p q; cases q <;> simp
  map_smul' z x := by funext p q; cases q <;> simp

def d : Ambient C →ₗ[ℂ] Ambient C := K.h+K.v

@[simp] theorem h_zero (x : Ambient C) (q : ℕ) : K.h x 0 q=0 := rfl
@[simp] theorem h_succ (x : Ambient C) (p q : ℕ) : K.h x (p+1) q=K.horizontal p q (x p q) := rfl
@[simp] theorem v_zero (x : Ambient C) (p : ℕ) : K.v x p 0=0 := rfl
@[simp] theorem v_succ (x : Ambient C) (p q : ℕ) : K.v x p (q+1)=K.vertical p q (x p q) := rfl

theorem d_apply (x : Ambient C) (p q : ℕ) : K.d x p q=K.h x p q+K.v x p q := rfl

theorem h_square (x : Ambient C) : K.h (K.h x)=0 := by
  funext p q
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero => exact (K.horizontal 0 q).map_zero
    | succ p => exact K.horizontal_square p q _

theorem v_square (x : Ambient C) : K.v (K.v x)=0 := by
  funext p q
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero => exact (K.vertical p 0).map_zero
    | succ q => exact K.vertical_square p q _

theorem h_v (x : Ambient C) : K.h (K.v x)+K.v (K.h x)=0 := by
  funext p q
  cases p with
  | zero => cases q <;> simp
  | succ p =>
    cases q with
    | zero => simp
    | succ q => exact K.anticommute p q _

theorem d_square (x : Ambient C) : K.d (K.d x)=0 := by
  change K.h (K.h x+K.v x)+K.v (K.h x+K.v x)=0
  rw [map_add,map_add,K.h_square,K.v_square,zero_add,add_zero]
  exact K.h_v x

theorem h_diagonal {m : ℤ} {x : Ambient C} (hx : x ∈ diagonal C m) : K.h x ∈ diagonal C (m+1) := by
  intro p q hpq
  cases p with
  | zero => rfl
  | succ p => rw [K.h_succ,hx p q (by omega),map_zero]

theorem v_diagonal {m : ℤ} {x : Ambient C} (hx : x ∈ diagonal C m) : K.v x ∈ diagonal C (m+1) := by
  intro p q hpq
  cases q with
  | zero => rfl
  | succ q => rw [K.v_succ,hx p q (by omega),map_zero]

theorem d_diagonal {m : ℤ} {x : Ambient C} (hx : x ∈ diagonal C m) : K.d x ∈ diagonal C (m+1) :=
  (diagonal C (m+1)).add_mem (K.h_diagonal hx) (K.v_diagonal hx)

theorem h_single (p q : ℕ) (x : C p q) : K.h (single C p q x)=single C (p+1) q (K.horizontal p q x) := by
  classical
  funext i j
  cases i with
  | zero => simp [single]
  | succ i =>
    by_cases hi : i=p
    · subst i
      by_cases hj : j=q
      · subst j; simp
      · simp [single,hj]
    · simp [single,hi]

theorem v_single (p q : ℕ) (x : C p q) : K.v (single C p q x)=single C p (q+1) (K.vertical p q x) := by
  classical
  funext i j
  by_cases hi : i=p
  · subst i
    cases j with
    | zero => simp [single]
    | succ j =>
      by_cases hj : j=q
      · subst j; simp
      · simp [single,hj]
  · cases j <;> simp [single,hi]

theorem d_single (p q : ℕ) (x : C p q) : K.d (single C p q x)=
    single C (p+1) q (K.horizontal p q x)+single C p (q+1) (K.vertical p q x) := by
  change K.h (single C p q x)+K.v (single C p q x)=_
  rw [K.h_single,K.v_single]

end Diagram
end ANNS.FirstQuadrant
