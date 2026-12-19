module

public import ANNS.ChapterIII.NormalizedDualBound

/-! # ANNS III.2.107. Transformation of Wirtinger symbols by the holomorphic and conjugate blocks -/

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

theorem dualD_basis (B : Mat n) (φ : H n → ℝ) (z : H n) (i : Fin n) :
    dualD B φ z i = ∑ j, B j i * dualD 1 φ z j := by
  have h := dualD_expand (1 : Mat n) φ z (B *ᵥ e i)
  rw [one_mulVec] at h
  change D _ _ (B *ᵥ e i) = _
  rw [h]
  simp only [OneOne.e,mulVec_single_one]
  rfl

theorem dualSide_basis (t : Side) (B : Mat n) (φ : H n → ℝ) (z : H n) (i : Fin n) :
    dualSide t B φ z i = ∑ j, dualSide t 1 φ z j * Bidegree.block B t j i := by
  cases t with
  | hol =>
    rw [dualSide,dualD_basis]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  | anti =>
    change conj (dualD B φ z i) = _
    rw [dualD_basis,map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (map_mul _ _ _).trans (mul_comm _ _)

theorem back_symbol (t : Side) (B : Mat n) (φ : H n → ℝ) (z : H n) (v : Alg n) :
    back B (symbolPlus t (dualSide t 1 φ z) v) =
      symbolPlus t (dualSide t B φ z) (back B v) := by
  simp only [symbolPlus_apply,map_sum,map_smul,map_mul,back_basis,Finset.sum_mul,
    smul_mul_assoc,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualSide_basis,Finset.sum_smul]

theorem dualSide_id (t : Side) (hφ : DifferentiableAt ℝ φ z) (i : Fin n) :
    dualSide t 1 φ z i =
      (1/2:ℂ) * (fderiv ℝ (ofReal ∘ φ) z (e i) +
        phaseD t * fderiv ℝ (ofReal ∘ φ) z (I • e i)) := by
  cases t with
  | hol =>
    change D (ofReal ∘ φ) z ((1 : Mat n) *ᵥ e i) = _
    rw [one_mulVec,D,phaseD]
    ring
  | anti =>
    change conj (D (ofReal ∘ φ) z ((1 : Mat n) *ᵥ e i)) = _
    rw [one_mulVec,← real_anti hφ,Db,phaseD]
    ring

end ANNS.ChapterIII.Bidegree.FiberHodge
