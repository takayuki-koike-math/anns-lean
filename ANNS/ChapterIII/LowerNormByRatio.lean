module

public import ANNS.ChapterIII.TopNormComparison

/-! # ANNS III.2.111. A reverse inequality with only the volume ratio as loss -/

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

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

variable {G R B : Mat n} {γ : Fin n → ℝ}

set_option maxRecDepth 4096

theorem diagonal_ratio_bound (h : ∀ i,1 ≤ γ i) (S : Idx n) :
    1 ≤ (diag γ).det * (antiFactor γ S : ℂ)⁻¹ := by
  have hp : 0 < antiFactor γ S := zero_lt_one.trans_le (antiFactor_ge h S)
  have ht : antiFactor γ S ≤ ∏ i,γ i :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _ ↦ zero_le_one.trans (h i)) (fun i _ _ ↦ h i)
  rw [diag,det_diagonal,← Complex.ofReal_prod,← Complex.ofReal_inv,← Complex.ofReal_mul]
  exact Complex.le_def.mpr ⟨(one_le_div hp).mpr ht |>.trans_eq (div_eq_mul_inv _ _),rfl⟩

theorem diagonal_reverse (h : ∀ i,1 ≤ γ i) {M : Mat r} (hm : M.PosDef)
    {v : Coeff n r} (hv : ∀ i,ofType n q (v i)) :
    fiber 1 M v v ≤ (diag γ).det ^ 2 * fiber (diag γ) M v v := by
  rw [sq,mul_assoc,diagonal_density (fun i ↦ zero_lt_one.trans_le (h i)) M hv,
    Finset.mul_sum,fiber_expand (pull_unit n)]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (hm.posSemidef.dotProduct_mulVec_nonneg _) (diagonal_ratio_bound h S)

theorem reverse_norm (hg : G.PosDef) (hr : R.PosDef) (he : (R-G).PosSemidef)
    {a : ℝ} (ha : (a : ℂ) * G.det = R.det) {M : Mat r} (hm : M.PosDef)
    {v : Coeff n r} (hv : ∀ i,ofType n q (v i)) :
    (fiber G M v v).re ≤ a ^ 2 * (fiber R M v v).re := by
  let d := increasingFrame hg hr.isHermitian
  have hh := diagonal_reverse (d.ge_one he) hm (v := backCoeff d.B v)
    (fun i ↦ back_type d.B (hv i))
  have ht : (diag d.γ).det = (a : ℂ) := mul_right_cancel₀ hg.det_pos.ne' (d.ratio.trans ha.symm)
  rw [d.normal_fiber hg,d.diagonal_fiber hr,ht,← Complex.ofReal_pow] at hh
  simpa only [Complex.re_ofReal_mul] using (Complex.le_def.mp hh).1

end ANNS.ChapterIII.Bidegree.FiberHodge
