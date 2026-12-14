module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-! # Torus height calculations from Appendix pp. 848-849, ANNS I.8.11

These are derivatives of the actual parameterized height, not supplied formulas.
The global smooth-submanifold and handle-attachment constructions remain separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Real
open scoped Matrix

namespace ANNS.TorusHeight

def height (u v : ℝ) : ℝ := (2+cos v)*cos u
def param (u v : ℝ) : ℝ × ℝ × ℝ :=
  ((2+cos v)*cos u,(2+cos v)*sin u,sin v)

theorem hasDerivAt_u (u v : ℝ) :
    HasDerivAt (fun s ↦ height s v) (-(2+cos v)*sin u) u := by
  convert (hasDerivAt_cos u).const_mul (2+cos v) using 1 <;> first | rfl | ring

theorem hasDerivAt_v (u v : ℝ) :
    HasDerivAt (height u) (-sin v*cos u) v := by
  exact ((hasDerivAt_cos v).const_add 2).mul_const (cos u)

theorem deriv_u (u v : ℝ) : deriv (fun s ↦ height s v) u = -(2+cos v)*sin u :=
  (hasDerivAt_u u v).deriv

theorem deriv_v (u v : ℝ) : deriv (height u) v = -sin v*cos u :=
  (hasDerivAt_v u v).deriv

theorem critical_iff (u v : ℝ) :
    (deriv (fun s ↦ height s v) u=0 ∧ deriv (height u) v=0) ↔ sin u=0 ∧ sin v=0 := by
  rw [deriv_u,deriv_v]
  have hpos : 0 < 2+cos v := by linarith [neg_one_le_cos v]
  constructor
  · rintro ⟨hu,hv⟩
    have hsu : sin u=0 := (mul_eq_zero.mp hu).resolve_left (neg_ne_zero.mpr (ne_of_gt hpos))
    have hcu : cos u ≠ 0 := by
      intro h
      have hs := sin_sq_add_cos_sq u
      rw [hsu,h] at hs
      norm_num at hs
    exact ⟨hsu,neg_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hcu)⟩
  · rintro ⟨hu,hv⟩
    simp [hu,hv]

theorem deriv_uu (u v : ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ height t v) s) u = -(2+cos v)*cos u := by
  simp_rw [deriv_u]
  exact ((hasDerivAt_sin u).const_mul (-(2+cos v))).deriv

theorem deriv_uv (u v : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ height s t) u) v = sin v*sin u := by
  simp_rw [deriv_u]
  convert (((hasDerivAt_cos v).const_add 2).neg.mul_const (sin u)).deriv using 1
  ring

theorem deriv_vu (u v : ℝ) :
    deriv (fun s ↦ deriv (height s) v) u = sin v*sin u := by
  simp_rw [deriv_v]
  convert ((hasDerivAt_cos u).const_mul (-sin v)).deriv using 1
  ring

theorem deriv_vv (u v : ℝ) :
    deriv (deriv (height u)) v = -cos v*cos u := by
  simp_rw [show deriv (height u) = (fun t ↦ -sin t*cos u) by funext t; exact deriv_v u t]
  exact ((hasDerivAt_sin v).neg.mul_const (cos u)).deriv

/-- The coordinate Hessian built from the actual iterated partial derivatives. -/
def hessian (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun s ↦ deriv (fun t ↦ height t v) s) u,
     deriv (fun t ↦ deriv (fun s ↦ height s t) u) v;
     deriv (fun s ↦ deriv (height s) v) u,deriv (deriv (height u)) v]

theorem hessian_formula (u v : ℝ) :
    hessian u v = !![-(2+cos v)*cos u,sin v*sin u;sin v*sin u,-cos v*cos u] := by
  simp only [hessian,deriv_uu,deriv_uv,deriv_vu,deriv_vv]

theorem hessian_diagonal {u v : ℝ} (hu : sin u=0) (hv : sin v=0) :
    hessian u v = Matrix.diagonal ![-(2+cos v)*cos u,-cos v*cos u] := by
  rw [hessian_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hu,hv,Matrix.diagonal]

theorem critical_param_iff (u v : ℝ) :
    sin u=0 ∧ sin v=0 ↔
      param u v=(3,0,0) ∨ param u v=(1,0,0) ∨
        param u v=(-3,0,0) ∨ param u v=(-1,0,0) := by
  constructor
  · rintro ⟨hu,hv⟩
    have hcu : cos u=1 ∨ cos u = -1 := by
      have h := sin_sq_add_cos_sq u
      rw [hu] at h
      have hz : cos u^2=1 := by nlinarith
      rcases le_total 0 (cos u) with hpos | hneg
      · left; nlinarith
      · right; nlinarith
    have hcv : cos v=1 ∨ cos v = -1 := by
      have h := sin_sq_add_cos_sq v
      rw [hv] at h
      have hz : cos v^2=1 := by nlinarith
      rcases le_total 0 (cos v) with hpos | hneg
      · left; nlinarith
      · right; nlinarith
    rcases hcu with hcu | hcu <;> rcases hcv with hcv | hcv <;>
      norm_num [param,hu,hv,hcu,hcv]
  · intro h
    have hpos : 0 < 2+cos v := by linarith [neg_one_le_cos v]
    rcases h with h | h | h | h
    all_goals
      have hy := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h
      have hz := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h
      change (2+cos v)*sin u=0 at hy
      change sin v=0 at hz
      exact ⟨(mul_eq_zero.mp hy).resolve_left (ne_of_gt hpos),hz⟩

theorem values_and_hessians :
    height 0 0=3 ∧ height 0 π=1 ∧ height π 0 = -3 ∧ height π π = -1 ∧
    hessian 0 0 = !![-3,0;0,-1] ∧ hessian 0 π = !![-1,0;0,1] ∧
    hessian π 0 = !![3,0;0,1] ∧ hessian π π = !![1,0;0,-1] := by
  norm_num [height,hessian_formula]

theorem nondegenerate_four :
    (hessian 0 0).det ≠ 0 ∧ (hessian 0 π).det ≠ 0 ∧
    (hessian π 0).det ≠ 0 ∧ (hessian π π).det ≠ 0 := by
  norm_num [hessian_formula,Matrix.det_fin_two]

end ANNS.TorusHeight
