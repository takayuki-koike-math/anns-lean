module

public import ANNS.ChapterIII.CurvatureSum

/-! # ANNS III.2.110. Relative metric eigenvalues are at least one and fibre norms transform by pullback -/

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

theorem Coframe.ge_one (d : Coframe G R) (h : (R - G).PosSemidef) (i : Fin n) :
    1 ≤ d.γ i := by
  have he : pull (R-G) d.B = diag d.γ - 1 := by
    rw [← d.spectrum,← d.unit]
    simp only [OneOne.pull,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
  have hp := (Sylvester.posSemidef_pull _ d.nonsingular).mpr h
  rw [he] at hp
  have hi : 0 ≤ (diag d.γ - 1) i i := hp.diag_nonneg
  rw [Matrix.sub_apply,one_apply_eq,diag,diagonal_apply_eq] at hi
  exact (Complex.le_def.mp (sub_nonneg.mp hi)).1

theorem Coframe.ratio (d : Coframe G R) :
    (diag d.γ).det * G.det = R.det := by
  rw [← d.spectrum,det_pull,mul_right_comm,det_normal d.unit,one_mul]

def backCoeff (B : Mat n) (v : Coeff n r) : Coeff n r := fun i ↦ back B (v i)

theorem fiber_pull (hg : G.PosDef) (he : B.det ≠ 0)
    (M : Mat r) (v w : Coeff n r) :
    fiber (pull G B) M (backCoeff B v) (backCoeff B w) = fiber G M v w := by
  simp only [fiber,backCoeff,metricGram_pull hg he]

theorem Coframe.normal_fiber (d : Coframe G R) (hg : G.PosDef)
    (M : Mat r) (v w : Coeff n r) :
    fiber 1 M (backCoeff d.B v) (backCoeff d.B w) = fiber G M v w := by
  rw [← d.unit,fiber_pull hg d.nonsingular]

theorem Coframe.diagonal_fiber (d : Coframe G R) (hr : R.PosDef)
    (M : Mat r) (v w : Coeff n r) :
    fiber (diag d.γ) M (backCoeff d.B v) (backCoeff d.B w) = fiber R M v w := by
  rw [← d.spectrum,fiber_pull hr d.nonsingular]

end ANNS.ChapterIII.Bidegree.FiberHodge
