module

public import ANNS.ChapterIII.JacobianEntries

/-! # ANNS III.1, (125). The two chain rules as equalities of smooth coefficients -/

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

theorem D_expand_sum (f : H n → ℂ) (x w : H n) :
    D f x w = ∑ i, D f x (e i) * w i := by
  change complexDifferential f x w = _
  conv_lhs => rw [← NormalCoordinates.coordinates_sum w,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]
  rfl

namespace Substitution

theorem partial_scalarMap (h : Substitution F U V) (s : Side) (a : Scalar V) (j : Fin n) :
    partialOp (direction U) s j (h.scalarMap a) =
      ∑ i, byScalar (h.entry s i j) (h.scalarMap (partialOp (direction V) s i a)) := by
  apply scalar_ext
  intro y hy
  have he : (h.scalarMap a).val =ᶠ[𝓝 y] a.val ∘ F := h.scalarBack_eq a hy
  have hf := (h.analytic y hy).differentiableAt
  have ha := scalar_diff a (h.map hy)
  rw [Submodule.coe_sum,Finset.sum_apply]
  cases s with
  | hol =>
    rw [partial_hol _ _ hy,D_congr he,D_chain ha hf,D_expand_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [byScalar_apply,h.entry_apply hy,h.scalarMap_apply _ hy,partial_hol _ _ (h.map hy),
      mul_comm]
    exact congrArg (· * D a.val (F y) (e i)) (hol_apply F y i j).symm
  | anti =>
    rw [partial_anti _ _ hy,Db_congr he,Db_chain ha hf,Db_expand]
    apply Finset.sum_congr rfl
    intro i _
    rw [byScalar_apply,h.entry_apply hy,h.scalarMap_apply _ hy,partial_anti _ _ (h.map hy),
      mul_comm]
    exact congrArg (fun t ↦ conj t * Db a.val (F y) (e i)) (hol_apply F y i j).symm

end Substitution
end ANNS.ChapterIII.Bidegree
