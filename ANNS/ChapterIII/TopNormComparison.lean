module

public import ANNS.ChapterIII.DiagonalBundleDensity
public import ANNS.ChapterIII.MetricComparisonFrame

/-! # ANNS III.2.110. Formula (185) in a fixed coordinate chart, including the equality at q = 0 -/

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

variable {M : Mat r} {t : Coeff n r}

theorem formula_185_array (hg : G.PosDef) (hr : R.PosDef) (he : (R-G).PosSemidef)
    (hm : M.PosDef) (ht : ∀ i,ofType n q (t i)) :
    R.det * fiber R M t t ≤ G.det * fiber G M t t := by
  let d := increasingFrame hg hr.isHermitian
  have hh := diagonal_decrease (d.ge_one he) hm
    (v := backCoeff d.B t) (fun i ↦ back_type d.B (ht i))
  rw [d.normal_fiber hg,d.diagonal_fiber hr] at hh
  have hs := mul_le_mul_of_nonneg_left hh hg.det_pos.le
  rwa [← mul_assoc,mul_comm G.det,d.ratio] at hs

theorem formula_185_zero (hg : G.PosDef) (hr : R.PosDef) (M : Mat r)
    (ht : ∀ i,ofType n 0 (t i)) (s : Coeff n r) :
    R.det * fiber R M t s = G.det * fiber G M t s := by
  rw [top_det_cancel hr M ht,top_det_cancel hg M ht]

theorem formula_185_expansion (d : Coframe G R) (hr : R.PosDef)
    (M : Mat r) (ht : ∀ i,ofType n q (t i)) :
    R.det * fiber R M t t = G.det *
      ∑ S,(antiFactor d.γ S : ℂ)⁻¹ * slotNorm M (backCoeff d.B t) S := by
  rw [← diagonal_density (d.positive hr) M (v := backCoeff d.B t)
    (fun i ↦ back_type d.B (ht i)),d.diagonal_fiber hr,← mul_assoc,mul_comm G.det,d.ratio]

end ANNS.ChapterIII.Bidegree.FiberHodge
