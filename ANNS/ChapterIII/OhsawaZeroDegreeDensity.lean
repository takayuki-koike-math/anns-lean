module

public import ANNS.ChapterIII.OhsawaWeakPrimitive

/-! # ANNS III.2.192. The complementary eigenvalue product on exterior forms of type (0,q). -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

open ComplexTangent Bidegree Bidegree.FiberHodge ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open Bidegree.WithFrame Bidegree.WithFrame.Connection.Radial Set.powersetCard
open Bidegree.WithFrame.Connection Positivity
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5100
variable {n p q r : ℕ} {S : Idx n} {v : Alg n} {G R : Mat n} {γ : Fin n → ℝ}

def remainderFactor (γ : Fin n → ℝ) (S : Idx n) : ℝ :=
  ∏ i ∈ Finset.univ \ rightIndices S, γ i

theorem remainder_ge (h : ∀ i, 1 ≤ γ i) (S : Idx n) : 1 ≤ remainderFactor γ S :=
  Finset.one_le_prod₀ fun i _ => h i

theorem remainder_mul (γ : Fin n → ℝ) (S : Idx n) :
    (remainderFactor γ S : ℂ) * (antiFactor γ S : ℂ) = (diag γ).det := by
  rw [← Complex.ofReal_mul,remainderFactor,antiFactor,Finset.prod_sdiff
    (Finset.subset_univ _),FiberHodge.diag,Matrix.det_diagonal,Complex.ofReal_prod]

theorem back_bottom (γ : Fin n → ℝ) (hv : ofType 0 q v) (S : Idx n) :
    (exteriorBasis n).repr (back (diag γ) v) S =
      (antiFactor γ S : ℂ) * (exteriorBasis n).repr v S := by
  refine type_induction (p := 0) (q := q)
    (fun v => (exteriorBasis n).repr (back (diag γ) v) S =
      (antiFactor γ S : ℂ) * (exteriorBasis n).repr v S) ?_ ?_ ?_ ?_ hv
  · intro J K
    have he : factors γ J = 1 := by simp [factors]
    rw [diagonal_blade,he,one_mul,map_smul,Finsupp.smul_apply,smul_eq_mul]
    by_cases e : S = code J K
    · subst S
      rw [antiFactor_code]
    simp [blade,e]
  · simp
  · intro x y hx hy
    simp only [map_add,Finsupp.add_apply,hx,hy,mul_add]
  · intro c x hx
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,hx,mul_left_comm c]

theorem density_bottom (h : ∀ i, 0 < γ i) (hv : ofType 0 q v) (S : Idx n) :
    (exteriorBasis n).repr (densityMap (diag γ) v) S =
      (remainderFactor γ S : ℂ) * (exteriorBasis n).repr v S := by
  have he := back_bottom γ (densityMap_type (diag γ) hv) S
  have eq : back (diag γ) (densityMap (diag γ) v) = (diag γ).det • v := by
    have hx := dual_density (diag_posDef h) v
    rw [dualMap_apply,diag_transpose] at hx
    exact (inv_smul_eq_iff₀ (diag_posDef h).det_pos.ne').mp hx
  rw [eq,map_smul,Finsupp.smul_apply,smul_eq_mul,← remainder_mul γ S] at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (antiFactor_pos h S).ne')
  rw [← he,mul_comm _ (antiFactor γ S : ℂ),mul_assoc]

end ANNS.ChapterIII.Ohsawa.Hartogs

