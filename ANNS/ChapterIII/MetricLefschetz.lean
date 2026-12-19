module

public import ANNS.ChapterIII.MetricStarChange
public import ANNS.ChapterIII.LefschetzCount

/-! # ANNS III.2.105. The pointwise adjoint of L in any holomorphic coordinates -/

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

variable {A B J : Mat n}

def lower (A : Mat n) : Module.End ℂ (Alg n) :=
  inverseStar A * wedgeOp A * metricHodge A

theorem lower_formula (A : Mat n) (v : Alg n) :
    lower A v = inverseStar A (wedgeOp A (metricHodge A v)) := rfl

theorem normal_L (e : pull A B = 1) (v : Alg n) :
    back B (wedgeOp A v) = L n (back B v) := by
  rw [wedgeOp_apply,map_mul,back_oneOne,e,L,wedgeOp_apply]

theorem normal_lower (e : pull A B = 1) (v : Alg n) :
    back B (lower A v) = Λ n (back B v) := by
  rw [lower_formula,inverse_apply,normal_star e,normal_star e,normal_star e,
    normal_L e,normal_star e,lambda_star]
  rfl

theorem lower_pull (ha : A.PosDef) (hj : J.det ≠ 0) (v : Alg n) :
    lower (pull A J) (back J v) = back J (lower A v) := by
  rw [lower_formula,lower_formula,inverse_apply,inverse_apply,metricHodge_pull ha hj,
    wedgeOp_apply,wedgeOp_apply,← back_oneOne,← map_mul,metricHodge_pull ha hj,
    metricHodge_pull ha hj,metricHodge_pull ha hj]

theorem lower_omega (ha : A.PosDef) :
    lower A (ppForm singleRow A) = (n:ℂ) • 1 := by
  obtain ⟨B,hb,e⟩ := formula_97 ha
  apply back_injective hb
  rw [normal_lower e,back_oneOne,e,map_smul,map_one,Λ_omega]

theorem lower_adjoint (ha : A.PosDef) (v w : Alg n) :
    metricGram A (lower A v) w = metricGram A v (wedgeOp A w) := by
  obtain ⟨B,_,e⟩ := formula_97 ha
  rw [normal_gram e,normal_gram e,normal_L e,normal_lower e]
  exact (lef_adjoint n).symm _ _

theorem metricGram_ext (ha : A.PosDef)
    (h : ∀ t,metricGram A v t = metricGram A w t) : v = w := by
  obtain ⟨B,hb,e⟩ := formula_97 ha
  apply back_injective hb
  apply gram_ext
  intro z
  obtain ⟨t,rfl⟩ := back_surjective hb z
  rw [← normal_gram e,← normal_gram e,h]

theorem adjoint_formula (ha : A.PosDef) (h : ∀ t,metricGram A w t =
    metricGram A v (wedgeOp A t)) :
    w = (starEquiv ha).symm (wedgeOp A (starEquiv ha v)) :=
  metricGram_ext ha fun t ↦ (h t).trans (lower_adjoint ha v t).symm

end ANNS.ChapterIII.Bidegree.FiberHodge
