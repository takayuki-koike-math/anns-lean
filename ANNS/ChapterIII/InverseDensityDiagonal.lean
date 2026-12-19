module

public import ANNS.ChapterIII.LineEnergyPolarization

/-! # ANNS III.2.110. Inverse-curvature comparison, first in a diagonal frame -/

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

theorem inverse_diagonal (h : ∀ i,1 ≤ γ i) (hr : R.PosSemidef)
    (hv : ofType n (q+1) v) (hw : ofType n (q+1) w)
    (he : lineOperator 1 R v = u) (hf : lineOperator (diag γ) R w = u) :
    (diag γ).det * metricGram (diag γ) w u ≤ gram v u := by
  let y := densityMap (diag γ) w
  have hy := densityMap_type (diag γ) hw
  have hh := energy_increases h hr hy
  rw [dual_density (diag_posDef (fun i ↦ zero_lt_one.trans_le (h i))),hf] at hh
  have ht := variational_bound hr hv hy he
  have hs : gram u v = gram v u := by
    rw [← he,line_pair_symm hr.isHermitian hv hv]
  rw [hs] at ht
  rw [← density_gram]
  exact le_of_add_le_add_left (ht.trans
    ((add_le_add_right hh _).trans_eq (add_comm (gram v u) (gram u y))))

theorem inverse_diagonal_eq (h : ∀ i,0 < γ i) (hr : R.IsHermitian)
    (hv : ofType n 1 v) (hw : ofType n 1 w)
    (he : lineOperator 1 R v = u) (hf : lineOperator (diag γ) R w = u) :
    (diag γ).det * metricGram (diag γ) w u = gram v u := by
  have hy := densityMap_type (diag γ) hw
  have hh := line_one_unchanged h R hy
  rw [dual_density (diag_posDef h),hf] at hh
  rw [← density_gram,← he,← line_pair_symm hr hy hv,← hh,he,← he,
    line_pair_symm hr hv hv]

end ANNS.ChapterIII.Bidegree.FiberHodge
