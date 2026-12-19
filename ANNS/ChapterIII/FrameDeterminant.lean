module

public import ANNS.ChapterIII.FrameLetters

/-! # ANNS III.2.96. A genuine exterior product evaluates by the determinant, and all other degrees vanish -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

def detRows (v : Fin d → H n) : Letters n [⋀^Fin d]→ₗ[ℂ] ℂ :=
  (Pi.basisFun ℂ (Fin d)).det.compLinearMap (rows v)

def part (v : Fin d → H n) (k : ℕ) : Letters n [⋀^Fin k]→ₗ[ℂ] ℂ :=
  if h : k = d then (h.symm ▸ detRows v) else 0

def evaluate (v : Fin d → H n) : Alg n →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating (part v)

theorem evaluate_word (v : Fin d → H n) (u : Fin d → Letters n) :
    evaluate v (ιMulti ℂ d u) = detRows v u := by
  simp [evaluate,liftAlternating_apply_ιMulti,part]

theorem evaluate_other (v : Fin d → H n) (u : Fin k → Letters n) (h : k ≠ d) :
    evaluate v (ιMulti ℂ k u) = 0 := by
  simp [evaluate,liftAlternating_apply_ιMulti,part,h]

theorem evaluate_det (v : Fin d → H n) (u : Fin d → Letters n) :
    evaluate v (ιMulti ℂ d u) = (Matrix.of (fun i j ↦ evalOne (v i) (u j))).det := by
  rw [evaluate_word,detRows,AlternatingMap.compLinearMap_apply,Module.Basis.det_apply]
  congr 1

def cols (u : Fin d → Letters n) : H n →ₗ[ℝ] H d :=
  LinearMap.pi (fun i ↦ evalReal (u i))

def realDet (d : ℕ) : H d [⋀^Fin d]→ₗ[ℝ] ℂ where
  toMultilinearMap := (Pi.basisFun ℂ (Fin d)).det.toMultilinearMap.restrictScalars ℝ
  map_eq_zero_of_eq' v _ _ e h := (Pi.basisFun ℂ (Fin d)).det.map_eq_zero_of_eq v e h

def determinant (u : Fin d → Letters n) : H n [⋀^Fin d]→ₗ[ℝ] ℂ :=
  (realDet d).compLinearMap (cols u)

theorem determinant_eq (u : Fin d → Letters n) (v : Fin d → H n) :
    determinant u v = evaluate v (ιMulti ℂ d u) := by
  rw [evaluate_det,← Matrix.det_transpose]
  change (Pi.basisFun ℂ (Fin d)).det (cols u ∘ v) = _
  rw [Module.Basis.det_apply]
  congr 1

end ANNS.ChapterIII.Bidegree.Frame
