module

public import ANNS.ChapterIII.JacobianWedgeClosed
public import ANNS.ChapterIII.ChainOperations

/-! # ANNS III.1, p.373. Formula (125) for arbitrary smooth forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

namespace Substitution

theorem pullForm_coefficient (h : Substitution F U V) (s : Side) (i : Fin m) (b : Scalar V) :
    h.pullForm (b ⊗ₜ[ℂ] basisGen s i) =
      ∑ j, byScalar (h.entry s i j) (h.scalarMap b) ⊗ₜ[ℂ] basisGen s j := by
  have he := h.pullForm_prepend s i (b ⊗ₜ[ℂ] 1)
  simpa only [prepend_pure,h.pullForm_scalar,wedgeRow_pure,mul_one] using he

theorem pullForm_d_scalar (h : Substitution F U V) (s : Side) (a : Scalar V) :
    h.pullForm (onForms V s (a ⊗ₜ[ℂ] 1)) = onForms U s (h.pullForm (a ⊗ₜ[ℂ] 1)) := by
  rw [h.pullForm_scalar]
  simp only [onForms,derivative,derive_simple,map_sum,mul_one,h.pullForm_coefficient,
    h.partial_scalarMap,sum_tmul]
  rw [Finset.sum_comm]

theorem pullForm_step (h : Substitution F U V) (s t : Side) (i : Fin m) (w : Field (Scalar V) m)
    (ih : h.pullForm (onForms V s w) = onForms U s (h.pullForm w)) :
    h.pullForm (onForms V s (prepend t i w)) = onForms U s (h.pullForm (prepend t i w)) := by
  have he : onForms V s (prepend t i w) + prepend t i (onForms V s w) = 0 := by
    exact derive_prepend_zero (partialOp (direction V) s) s t i w
  have hp := congrArg h.pullForm he
  rw [map_add,map_zero,h.pullForm_prepend,ih] at hp
  rw [h.pullForm_prepend]
  exact cancel_on_fields (M := Scalar U) (hp.trans (h.d_wedgeRow s t i _).symm)

/-- Both operators, including mixed-type forms, and holomorphic maps of different dimensions. -/
theorem formula_125 (h : Substitution F U V) (s : Side) (w : Field (Scalar V) m) :
    h.pullForm (onForms V s w) = onForms U s (h.pullForm w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    refine basis_induction (fun b ↦ h.pullForm (onForms V s (a ⊗ₜ[ℂ] b)) =
      onForms U s (h.pullForm (a ⊗ₜ[ℂ] b))) (h.pullForm_d_scalar s a) ?_ ?_ ?_ v
    · intro b c hb hc
      simp only [tmul_add,map_add,hb,hc]
    · intro c b hb
      simp only [tmul_smul,map_smul,hb]
    · exact fun t i b hb ↦ h.pullForm_step s t i (a ⊗ₜ[ℂ] b) hb
  | add x y hx hy => simp only [map_add,hx,hy]

theorem pullForm_d (h : Substitution F U V) (w : Field (Scalar V) m) :
    h.pullForm (d (direction V) w) = d (direction U) (h.pullForm w) :=
  intertwine_d h.pullForm (R := direction V) (S := direction U) h.formula_125 w

theorem pullForm_dc (h : Substitution F U V) (w : Field (Scalar V) m) :
    h.pullForm (dc (direction V) w) = dc (direction U) (h.pullForm w) :=
  intertwine_dc h.pullForm (R := direction V) (S := direction U) h.formula_125 w

theorem pullForm_ddc (h : Substitution F U V) (w : Field (Scalar V) m) :
    h.pullForm (d (direction V) (dc (direction V) w)) =
      d (direction U) (dc (direction U) (h.pullForm w)) := by
  rw [h.pullForm_d,h.pullForm_dc]

end Substitution
end ANNS.ChapterIII.Bidegree
