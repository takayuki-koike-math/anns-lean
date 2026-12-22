module

public import ANNS.ChapterIII.GramCauchy
public import ANNS.ChapterIII.LineChargeScalar

/-! # ANNS III.2.113. A sharp mixed-metric inequality using the charge of the smaller base metric -/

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

variable {F : Mat n}

theorem diagonal_charge (h : ∀ i,1 ≤ γ i) {r : ℝ} (hr : (diag γ).det = (r:ℂ))
    (hv : ofType n (q+1) v) :
    ((q+1:ℕ):ℝ) * (gram (densityMap (diag γ) v) (densityMap (diag γ) v)).re ≤
      r * (metricGram (diag γ) (lineOperator (diag γ) 1 v) v).re := by
  have hy := densityMap_type (diag γ) hv
  have hp := diag_posDef (fun i ↦ zero_lt_one.trans_le (h i))
  have ho : (1 : Mat n).PosDef := Matrix.PosDef.one
  have ht := energy_increases h ho.posSemidef hy
  rw [dual_density hp,line_scalar ho hy,gram_smul,gram_right_density hp (lineOperator (diag γ) 1 v) v,hr] at ht
  rw [← Complex.ofReal_natCast] at ht
  simpa only [Complex.re_ofReal_mul] using (Complex.le_def.mp ht).1

theorem mixed_cauchy (hg : G.PosDef) (hf : F.PosDef) (he : (F - G).PosSemidef)
    {r : ℝ} (hr : 0 < r) (hd : (r:ℂ) * G.det = F.det)
    (hv : ofType n (q+1) v) (u : Alg n) :
    r * ((q+1:ℕ):ℝ) * ‖metricGram F v u‖ ^ 2 ≤
      (metricGram G u u).re * (metricGram F (lineOperator F G v) v).re := by
  let d := increasingFrame hg hf.isHermitian
  have hr' : (diag d.γ).det = (r:ℂ) := mul_right_cancel₀ hg.det_pos.ne' (d.ratio.trans hd.symm)
  have hl := diagonal_charge (d.ge_one he) hr' (back_type d.B hv)
  have hc := gram_cauchy (densityMap (diag d.γ) (back d.B v)) (back d.B u)
  rw [density_gram,hr',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    ← d.spectrum,metricGram_pull hf d.nonsingular,← normal_gram d.unit,d.spectrum] at hc
  have hz : metricGram (diag d.γ) (lineOperator (diag d.γ) 1 (back d.B v)) (back d.B v) =
      metricGram F (lineOperator F G v) v := by
    rw [← d.unit,← d.spectrum,← back_lineOperator hf d.nonsingular,metricGram_pull hf d.nonsingular]
  rw [hz] at hl
  have ht := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (q+1))
  have hs := mul_le_mul_of_nonneg_left hl (Complex.nonneg_iff.mp (metricGram_nonneg hg u)).1
  apply le_of_mul_le_mul_left _ hr
  linarith only [ht,hs]

end ANNS.ChapterIII.Bidegree.FiberHodge
