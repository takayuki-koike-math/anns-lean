module

public import ANNS.ChapterIII.NormalizedDifferentials

/-! # ANNS III.2.107. Sharp gradient bound for either type of a real covector -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

open WithFrame.Connection

open Wirtinger
variable {φ : H n → ℝ} {z : H n}

theorem dualD_norm {A B : Mat n} (e : pull A B = 1) (v : H n) :
    OneOne.g A (B *ᵥ conj v) (B *ᵥ conj v) = 2 * ∑ i,‖v i‖^2 := by
  rw [g_eq,← h_pull,e,h_matrix,one_mulVec,dotProduct,Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (conj (v i) * star (conj (v i))).re = _
  rw [star_def,conj_conj,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ofReal_re]

theorem dualD_le {A B : Mat n} (e : pull A B = 1)
    (hφ : DifferentiableAt ℝ φ z) {ε : ℝ}
    (hb : ∀ v, |fderiv ℝ φ z v| ^ 2 ≤ ε^2 * OneOne.g A v v) :
    ∑ i, ‖dualD B φ z i‖^2 ≤ ε^2 / 2 := by
  have ht := hb (B *ᵥ conj (dualD B φ z))
  rw [linear_real hφ,dualD_test,ofReal_re,dualD_norm e,sq_abs] at ht
  let s := ∑ i, ‖dualD B φ z i‖^2
  change (2*s)^2 ≤ ε^2 * (2*s) at ht
  change s ≤ ε^2 / 2
  by_contra! hk
  have hp : 0 < s := lt_of_le_of_lt (by positivity) hk
  nlinarith [mul_pos hp (sub_pos.mpr hk)]

def dualSide (t : Side) (B : Mat n) (φ : H n → ℝ) (z : H n) : H n :=
  match t with
  | .hol => dualD B φ z
  | .anti => conj (dualD B φ z)

theorem dualSide_le (t : Side) {A B : Mat n} (e : pull A B = 1)
    (hφ : DifferentiableAt ℝ φ z) {ε : ℝ}
    (hb : ∀ v, |fderiv ℝ φ z v| ^ 2 ≤ ε^2 * OneOne.g A v v) :
    ∑ i, ‖dualSide t B φ z i‖^2 ≤ ε^2 / 2 := by
  cases t with
  | hol => exact dualD_le e hφ hb
  | anti =>
    have he (i : Fin n) : ‖dualSide .anti B φ z i‖ = ‖dualD B φ z i‖ :=
      Complex.norm_conj _
    simp only [he]
    exact dualD_le e hφ hb

end ANNS.ChapterIII.Bidegree.FiberHodge
