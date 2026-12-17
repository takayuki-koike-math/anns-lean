module

public import ANNS.ChapterIII.AdaptedFrame
public import ANNS.ChapterIII.QuadraticChart

/-! # ANNS III.1.14. The stretched unitary linear isomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

open NormalCoordinates

namespace Adapted

variable (A : Adapted ρ x r)

def stretch (i : Fin (m+1)) : ℂˣ :=
  if i = Fin.last m then Units.mk0 (A.τ:ℂ) (ofReal_ne_zero.mpr A.pos.ne') else 1

def L : H (m+1) ≃L[ℂ] H (m+1) :=
  ((LinearEquiv.piCongrRight (φ := fun _ ↦ ℂ) (ψ := fun _ ↦ ℂ)
    (fun i ↦ LinearEquiv.smulOfUnit (A.stretch i))).trans
    (Matrix.UnitaryGroup.toLinearEquiv A.U)).toContinuousLinearEquiv

def tang : H m →L[ℂ] H (m+1) :=
  (A.U.val.submatrix id Fin.castSucc).toLin'.toContinuousLinearMap

def b : H (m+1) := (A.τ:ℂ) • A.U.val.col (Fin.last m)

theorem tang_mem (z : H m) : A.tang z ∈ tangent ρ x := A.plane.image z

theorem del_b : del ρ x A.b = I/2 := by
  rw [b,map_smul,smul_eq_mul,A.normal]

theorem L_apply (w : H (m+1)) :
    A.L w = A.tang (fun j ↦ w j.castSucc) + w (Fin.last m) • A.b := by
  ext i
  change (A.U.val *ᵥ (fun j ↦ (A.stretch j : ℂ) * w j)) i =
    (A.U.val.submatrix id Fin.castSucc *ᵥ (fun j ↦ w j.castSucc)) i +
    w (Fin.last m) * ((A.τ:ℂ) * A.U.val i (Fin.last m))
  simp only [mulVec,dotProduct,Fin.sum_univ_castSucc,stretch,Fin.castSucc_ne_last,ite_false,
    ite_true,Units.val_one,Units.val_mk0,one_mul,Matrix.submatrix_apply,id_eq]
  ring

theorem L_coordinates (w : H (m+1)) (i : Fin (m+1)) :
    A.L w i = ∑ j : Fin m, A.U.val i j.castSucc * w j.castSucc +
      A.τ * A.U.val i (Fin.last m) * w (Fin.last m) := by
  rw [L_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem del_L (w : H (m+1)) : del ρ x (A.L w) = w (Fin.last m) * (I/2) := by
  rw [L_apply,map_add,show del ρ x (A.tang _) = 0 from A.tang_mem _,map_smul,
    del_b,zero_add,smul_eq_mul]

theorem derivative_L (hr : DifferentiableAt ℝ ρ x) (w : H (m+1)) :
    fderiv ℝ ρ x (A.L w) = -(w (Fin.last m)).im := by
  have h := A.del_L w
  rw [partial_eq hr] at h
  have he := congrArg Complex.re h
  simp [div_eq_mul_inv] at he
  linarith

end Adapted

end ANNS.ChapterIII.Hypersurface
