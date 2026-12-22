module

public import ANNS.ChapterIII.InverseDensityComparison

/-! # ANNS III.2.113. Normalization and positivity of the top line-bundle charge -/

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

theorem line_scalar (hg : G.PosDef) (hv : ofType n q v) :
    lineOperator G G v = (q:ℂ) • v := by
  obtain ⟨B,hb,e⟩ := formula_97 hg
  apply back_injective hb
  simp only [lineOperator,LinearMap.sub_apply,mul_apply_eq_comp,map_sub,
    normal_L e,normal_lower e,map_smul]
  have h := Λ_L (back_type B hv)
  rw [sub_self,zero_sub,neg_smul] at h
  exact neg_injective (by rw [neg_sub,h])

theorem line_energy_pos (hf : F.PosDef) (hr : R.PosSemidef) (hv : ofType n (q+1) v) :
    0 ≤ metricGram F (lineOperator F R v) v := by
  obtain ⟨B,hb,e⟩ := formula_97 hf
  have he := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hb)
  rw [normal_gram e,back_lineOperator hf he,e]
  exact energy_nonneg ((Sylvester.posSemidef_pull _ he).mpr hr) (back_type B hv)

theorem line_linear (a b : ℂ) (G R F : Mat n) (v : Alg n) :
    lineOperator F (R + a • F - b • G) v =
      lineOperator F R v + a • lineOperator F F v - b • lineOperator F G v := by
  have he : ppForm singleRow (R + a • F - b • G) =
      ppForm singleRow R + a • ppForm singleRow F - b • ppForm singleRow G := by
    simp only [ppForm,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      sub_smul,add_smul,mul_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.smul_sum]
  simp only [lineOperator_apply,he,add_mul,sub_mul,smul_mul_assoc,map_add,map_sub,map_smul,
    smul_sub]
  abel

theorem gram_right_density (hg : G.PosDef) (v w : Alg n) :
    gram v (densityMap G w) = G.det * metricGram G v w := by
  have he : conj G.det = G.det := by
    change star G.det = G.det
    rw [← Matrix.det_conjTranspose,hg.isHermitian.eq]
  rw [gram_symm,density_gram,map_mul,he,← metricGram_symm hg]

end ANNS.ChapterIII.Bidegree.FiberHodge
