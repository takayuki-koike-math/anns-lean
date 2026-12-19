module

public import ANNS.ChapterIII.ExteriorSymbolEnergy

/-! # ANNS III.2.107. The derivative of a real function on the dual unit ball in a normalized frame -/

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

def linearPart (f : H n → ℂ) (z : H n) : H n →ₗ[ℂ] ℂ where
  toFun := D f z
  map_add' := D_add f z
  map_smul' c v := D_smul f z v c

theorem real_anti (hφ : DifferentiableAt ℝ φ z) (v : H n) :
    Db (ofReal ∘ φ) z v = conj (D (ofReal ∘ φ) z v) := by
  have h : DifferentiableAt ℝ (ofReal ∘ φ) z := ofRealCLM.differentiableAt.comp z hφ
  have he := Db_conj h v
  simp only [Function.comp_apply,conj_ofReal] at he
  exact he

theorem linear_real (hφ : DifferentiableAt ℝ φ z) (v : H n) :
    fderiv ℝ φ z v = 2 * (D (ofReal ∘ φ) z v).re := by
  have h := real_deriv (ofReal ∘ φ) z v
  rw [real_anti hφ] at h
  have he : fderiv ℝ (ofReal ∘ φ) z v = (fderiv ℝ φ z v : ℂ) := by
    change fderiv ℝ (ofRealCLM ∘ φ) z v = _
    rw [fderiv_comp z ofRealCLM.differentiableAt hφ,ofRealCLM.fderiv]
    rfl
  rw [he] at h
  have hh := congrArg Complex.re h
  simpa only [ofReal_re,add_re,conj_re,two_mul] using hh

def dualD (B : Mat n) (φ : H n → ℝ) (z : H n) : H n :=
  fun i ↦ D (ofReal ∘ φ) z (B *ᵥ e i)

theorem dualD_expand (B : Mat n) (φ : H n → ℝ) (z v : H n) :
    D (ofReal ∘ φ) z (B *ᵥ v) = ∑ i, v i * dualD B φ z i := by
  change linearPart _ _ (B.mulVecLin v) = _
  conv_lhs => rw [← NormalCoordinates.coordinates_sum v,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem dualD_test (B : Mat n) (φ : H n → ℝ) (z : H n) :
    D (ofReal ∘ φ) z (B *ᵥ conj (dualD B φ z)) =
      ((∑ i, ‖dualD B φ z i‖^2 : ℝ) : ℂ) := by
  rw [dualD_expand,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change conj (dualD B φ z i) * dualD B φ z i = _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end ANNS.ChapterIII.Bidegree.FiberHodge
