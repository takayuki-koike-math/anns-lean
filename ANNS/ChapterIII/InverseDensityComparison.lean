module

public import ANNS.ChapterIII.InverseDensityDiagonal

/-! # ANNS III.2.110. Formula (186) and the equality for q = 1 without simultaneous diagonalization of the curvature -/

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

theorem Coframe.old_equation (d : Coframe G F) (hg : G.PosDef)
    (he : lineOperator G R v = u) :
    lineOperator 1 (pull R d.B) (back d.B v) = back d.B u := by
  rw [← d.unit,← back_lineOperator hg d.nonsingular,he]

theorem Coframe.new_equation (d : Coframe G F) (hf : F.PosDef)
    (he : lineOperator F R w = u) :
    lineOperator (diag d.γ) (pull R d.B) (back d.B w) = back d.B u := by
  rw [← d.spectrum,← back_lineOperator hf d.nonsingular,he]

theorem inverse_comparison (hg : G.PosDef) (hf : F.PosDef) (hle : (F-G).PosSemidef)
    (hr : R.PosSemidef) (hv : ofType n (q+1) v) (hw : ofType n (q+1) w)
    (he : lineOperator G R v = u) (he' : lineOperator F R w = u) :
    F.det * metricGram F w u ≤ G.det * metricGram G v u := by
  let d := increasingFrame hg hf.isHermitian
  have hs := inverse_diagonal (d.ge_one hle) ((Sylvester.posSemidef_pull _ d.nonsingular).mpr hr)
    (back_type d.B hv) (back_type d.B hw) (d.old_equation hg he) (d.new_equation hf he')
  rw [← d.spectrum,metricGram_pull hf d.nonsingular,← normal_gram d.unit,d.spectrum] at hs
  have hm := mul_le_mul_of_nonneg_left hs hg.det_pos.le
  rwa [← mul_assoc,mul_comm G.det,d.ratio] at hm

/-- At q = 1 even the order relation between the two metrics is unnecessary. -/
theorem inverse_equality (hg : G.PosDef) (hf : F.PosDef)
    (hr : R.IsHermitian) (hv : ofType n 1 v) (hw : ofType n 1 w)
    (he : lineOperator G R v = u) (he' : lineOperator F R w = u) :
    F.det * metricGram F w u = G.det * metricGram G v u := by
  let d := increasingFrame hg hf.isHermitian
  have hs := inverse_diagonal_eq (d.positive hf) (Sylvester.hermitian_pull hr d.B)
    (back_type d.B hv) (back_type d.B hw) (d.old_equation hg he) (d.new_equation hf he')
  rw [← d.spectrum,metricGram_pull hf d.nonsingular,← normal_gram d.unit,d.spectrum] at hs
  rw [← d.ratio,mul_comm _ G.det,mul_assoc,hs]

end ANNS.ChapterIII.Bidegree.FiberHodge
