module

public import ANNS.ChapterIII.OhsawaZeroDegreeDensity

/-! # ANNS III.2.192. Increase of the volume weighted norm on (0,q) forms. -/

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

theorem bottom_diagonal (h : ∀ i, 0 < γ i) (M : Mat r)
    {t : Coeff n r} (ht : ∀ i, ofType 0 q (t i)) :
    (diag γ).det * fiber (diag γ) M t t =
      ∑ S, (remainderFactor γ S : ℂ) * slotNorm M t S := by
  rw [density_expand,fiber_expand (pull_unit n)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have eq : coordinates 1 (fun i => densityMap (diag γ) (t i)) S =
      (remainderFactor γ S : ℂ) • coordinates 1 t S := by
    funext i
    simp only [coordinates,back_one,Pi.smul_apply,smul_eq_mul,density_bottom h (ht i)]
  rw [eq,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  rfl

theorem bottom_increase (h : ∀ i, 1 ≤ γ i) {M : Mat r} (hm : M.PosDef)
    {t : Coeff n r} (ht : ∀ i, ofType 0 q (t i)) :
    fiber 1 M t t ≤ (diag γ).det * fiber (diag γ) M t t := by
  rw [bottom_diagonal (fun i => zero_lt_one.trans_le (h i)) M ht,fiber_expand (pull_unit n)]
  refine Finset.sum_le_sum fun S _ => ?_
  have he : 1 ≤ (remainderFactor γ S : ℂ) := Complex.le_def.mpr ⟨remainder_ge h S,rfl⟩
  exact le_mul_of_one_le_left (hm.posSemidef.dotProduct_mulVec_nonneg _) he

theorem bottom_array (hg : G.PosDef) (hr : R.PosDef) (he : (R-G).PosSemidef)
    {M : Mat r} (hm : M.PosDef) {t : Coeff n r} (ht : ∀ i, ofType 0 q (t i)) :
    G.det * fiber G M t t ≤ R.det * fiber R M t t := by
  let a := increasingFrame hg hr.isHermitian
  have hi := bottom_increase (a.ge_one he) hm
    (t := backCoeff a.B t) (fun i => back_type a.B (ht i))
  rw [a.normal_fiber hg,a.diagonal_fiber hr] at hi
  have hh := mul_le_mul_of_nonneg_left hi hg.det_pos.le
  rwa [← mul_assoc G.det,mul_comm G.det (diag a.γ).det,a.ratio] at hh

end ANNS.ChapterIII.Ohsawa.Hartogs
