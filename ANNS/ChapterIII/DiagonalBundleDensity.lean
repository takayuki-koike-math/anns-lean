module

public import ANNS.ChapterIII.DiagonalDualBasis

/-! # ANNS III.2.110. Expansion of the norm density for vector bundles with arbitrary fibre metric -/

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

theorem pull_unit (n : ℕ) : OneOne.pull (1 : Mat n) (1 : Mat n) = 1 := by simp [OneOne.pull]

def slotNorm (M : Mat r) (v : Coeff n r) (S : Idx n) : ℂ :=
  star (coordinates 1 v S) ⬝ᵥ M *ᵥ coordinates 1 v S

theorem density_expand (G : Mat n) (M : Mat r) (v w : Coeff n r) :
    G.det * fiber G M v w = fiber 1 M (fun i ↦ densityMap G (v i)) w := by
  simp only [fiber,Finset.mul_sum,metricGram_one,density_gram]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem diagonal_density (h : ∀ i,0 < γ i) (M : Mat r)
    {v : Coeff n r} (hv : ∀ i,ofType n q (v i)) :
    (diag γ).det * fiber (diag γ) M v v =
      ∑ S,(antiFactor γ S : ℂ)⁻¹ * slotNorm M v S := by
  rw [density_expand,fiber_expand (pull_unit n)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have he : coordinates 1 (fun i ↦ densityMap (diag γ) (v i)) S =
      (antiFactor γ S : ℂ)⁻¹ • coordinates 1 v S := by
    funext i
    simp only [coordinates,back_one,Pi.smul_apply,smul_eq_mul,density_diagonal_read h (hv i)]
  rw [he,mulVec_smul,dotProduct_smul,smul_eq_mul]
  rfl

theorem diagonal_decrease (h : ∀ i,1 ≤ γ i) {M : Mat r} (hm : M.PosDef)
    {v : Coeff n r} (hv : ∀ i,ofType n q (v i)) :
    (diag γ).det * fiber (diag γ) M v v ≤ fiber 1 M v v := by
  rw [diagonal_density (fun i ↦ zero_lt_one.trans_le (h i)) M hv,fiber_expand (pull_unit n)]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have he : (antiFactor γ S : ℂ)⁻¹ ≤ 1 := by
    rw [← Complex.ofReal_inv]
    exact Complex.le_def.mpr ⟨inv_le_one_of_one_le₀ (antiFactor_ge h S),rfl⟩
  exact mul_le_of_le_one_left (hm.posSemidef.dotProduct_mulVec_nonneg _) he

end ANNS.ChapterIII.Bidegree.FiberHodge
