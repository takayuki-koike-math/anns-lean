module

public import ANNS.ChapterIII.CanonicalCancellation

/-! # ANNS III.2.110. Duality for the volume-weighted Hermitian pairing -/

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

/-- Riesz map of the volume-weighted form in the reference unit frame. -/
def densityMap (G : Mat n) : Module.End ℂ (Alg n) :=
  G.det • (back (Gᵀ)⁻¹).toLinearMap

/-- Its inverse; later used on both q and q-1. -/
def dualMap (G : Mat n) : Module.End ℂ (Alg n) :=
  G.det⁻¹ • (back Gᵀ).toLinearMap

theorem densityMap_apply (G : Mat n) (v : Alg n) :
    densityMap G v = G.det • back (Gᵀ)⁻¹ v := rfl

theorem densityMap_type (G : Mat n) (hv : ofType p q v) :
    ofType p q (densityMap G v) := type_smul _ (back_type _ hv)

theorem densityMap_one (v : Alg n) : densityMap 1 v = v := by
  simp only [densityMap_apply,det_one,transpose_one,inv_one,back_one,one_smul]

theorem dualMap_apply (G : Mat n) (v : Alg n) :
    dualMap G v = G.det⁻¹ • back Gᵀ v := rfl

theorem dualMap_type (G : Mat n) (hv : ofType p q v) :
    ofType p q (dualMap G v) := type_smul _ (back_type _ hv)

theorem dualMap_one (v : Alg n) : dualMap 1 v = v := by
  simp only [dualMap_apply,det_one,transpose_one,inv_one,back_one,one_smul]

theorem density_dual (hg : G.PosDef) (v : Alg n) :
    densityMap G (dualMap G v) = v := by
  rw [densityMap_apply,dualMap_apply,map_smul,back_mul,
    Matrix.mul_nonsing_inv Gᵀ ((isUnit_iff_isUnit_det _).mp hg.transpose.isUnit),
    back_one,smul_inv_smul₀ hg.det_pos.ne']

theorem dual_density (hg : G.PosDef) (v : Alg n) :
    dualMap G (densityMap G v) = v := by
  rw [densityMap_apply,dualMap_apply,map_smul,back_mul,
    Matrix.nonsing_inv_mul Gᵀ ((isUnit_iff_isUnit_det _).mp hg.transpose.isUnit),
    back_one,inv_smul_smul₀ hg.det_pos.ne']

theorem density_gram (G : Mat n) (u v : Alg n) :
    gram (densityMap G u) v = G.det * metricGram G u v := by
  rw [densityMap_apply,gram_smul]
  rfl

theorem dual_gram (hg : G.PosDef) (u v : Alg n) :
    G.det * metricGram G (dualMap G u) v = gram u v := by
  rw [← density_gram,density_dual hg]

theorem dual_top (hg : G.PosDef) (hv : ofType n 0 v) : dualMap G v = v := by
  rw [dualMap_apply,top_pull _ hv,det_transpose,inv_smul_smul₀ hg.det_pos.ne']

end ANNS.ChapterIII.Bidegree.FiberHodge
