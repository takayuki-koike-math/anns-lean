module

public import ANNS.ChapterIII.LocalLogPotential
public import ANNS.ChapterIII.QuadraticHessian

/-! # ANNS III.2.23. The two radial logarithms and their complex Hessians -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.FubiniStudy

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ComplexOrder Matrix

def region (c : ℝ) (n : ℕ) : Opens (H n) :=
  ⟨{z | 0 < radial c z},isOpen_lt continuous_const (radial_smooth c).continuous⟩

def potential (c : ℝ) (z : H n) := Real.log (radial c z)

theorem potential_smooth (c : ℝ) :
    ContDiffOn ℝ ∞ (potential c) (region c n : Set (H n)) :=
  (radial_smooth c).contDiffOn.log (fun _ h ↦ ne_of_gt h)

def curvature (c : ℝ) (z : H n) : Mat n :=
  hessian (fun w ↦ (potential c w : ℂ)) z

theorem curvature_entry {c : ℝ} (hx : 0 < radial c x) (i j : Fin n) :
    curvature c x i j =
      ((radial c x : ℂ) * (c * (if i = j then (1 : ℂ) else 0)) -
        c * conj (x i) * (c * x j)) / (radial c x : ℂ)^2 := by
  have he := hessian_log_real (U := region c n) (f := radial c)
    (radial_smooth c).contDiffOn (fun _ h ↦ h) (x := x) hx i j
  dsimp only at he
  rw [radial_hessian,radial_D,radial_Db] at he
  exact he

theorem curvature_curve {z : H 1} {c : ℝ} (hz : 0 < radial c z) :
    curvature c z 0 0 = c / (radial c z : ℂ)^2 := by
  rw [curvature_entry hz,ite_eq_left rfl,mul_one]
  congr 1
  rw [radial,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,sq_coe,Fin.sum_univ_one]
  ring

theorem affine_hessian {c : ℝ} (hx : 0 < radial c x) (a b : ℝ) :
    hessian (fun z ↦ ((a*potential c z + b : ℝ) : ℂ)) x = (a : ℂ) • curvature c x :=
  hessian_affine_of_smooth (potential_smooth c) a b hx

end ANNS.ChapterIII.FubiniStudy
