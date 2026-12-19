module

public import ANNS.ChapterIII.BladeBidegree
public import ANNS.ChapterIII.GramMatrixElements

/-! # ANNS III.2.105. The complementary bidegree and the even-dimensional sign -/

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

open Positivity TensorProduct

theorem type_add (hv : ofType p q v) (hw : ofType p q w) : ofType p q (v+w) := by
  rw [ofType,tmul_add]
  exact Submodule.add_mem _ hv hw

theorem type_zero : ofType p q (0 : Alg n) := by simp [ofType]

theorem type_smul (z : ℂ) (hv : ofType p q v) : ofType p q (z • v) := by
  rw [ofType,tmul_smul]
  exact Submodule.smul_mem _ _ hv

theorem conjugate_type (hv : ofType p q v) : ofType q p (barAlg n v) := by
  refine type_induction (fun w ↦ ofType q p (barAlg n w)) ?_
    (by rw [map_zero]; exact type_zero) ?_ ?_ hv
  · intro J K
    rw [blade,← monomial_basis,bar_monomial]
    exact type_smul _ (basis_type _ _)
  · intro a b ha hb
    rw [map_add]
    exact type_add ha hb
  · intro z a ha
    rw [barAlg_smul]
    exact type_smul _ ha

theorem hodge_type (hv : ofType p q v) : ofType (n-q) (n-p) (hodge n v) := by
  refine type_induction (fun w ↦ ofType (n-q) (n-p) (hodge n w)) ?_
    (by rw [map_zero]; exact type_zero) ?_ ?_ hv
  · intro J K
    rw [hodge_blade]
    exact type_smul _ (conjugate_type (complement_type J K))
  · intro a b ha hb
    rw [map_add]
    exact type_add ha hb
  · intro z a ha
    rw [map_smul]
    exact type_smul _ ha

theorem hodge_square (hv : ofType p q v) :
    hodge n (hodge n v) = (-1:ℂ)^(p+q) • v := by
  refine type_induction (fun w ↦ hodge n (hodge n w) = (-1:ℂ)^(p+q) • w) ?_
    (by simp) ?_ ?_ hv
  · intro J K
    rw [hodge_twice_basis,cardinal]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,smul_add]
  · intro z a ha
    rw [map_smul,map_smul,ha,smul_comm]

theorem gram_orthogonal (hv : ofType p q v) (hw : ofType k l w)
    (he : (p,q) ≠ (k,l)) : gram v w = 0 := by
  refine type_induction (fun t ↦ gram t w = 0) ?_ (gram_zero w) ?_ ?_ hv
  · intro J K
    rw [gram_symm,gram_coeff]
    have hz := LinearMap.mem_ker.mp (outside_degree he J K hw)
    rw [readCoeff_apply,smul_eq_mul,mul_one] at hz
    rw [hz,map_zero]
  · intro a b ha hb
    rw [gram_add,ha,hb,add_zero]
  · intro z a ha
    rw [gram_smul,ha,mul_zero]

end ANNS.ChapterIII.Bidegree.FiberHodge
