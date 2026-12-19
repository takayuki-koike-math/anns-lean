module

public import ANNS.ChapterIII.MetricStar
public import ANNS.ChapterIII.MatrixInertia

/-! # ANNS III.2.105. Independence of normalizing coordinates and isometry of the star -/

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

theorem metricGram_pull (ha : A.PosDef) (hj : J.det ≠ 0) (v w : Alg n) :
    metricGram (pull A J) (back J v) (back J w) = metricGram A v w := by
  obtain ⟨B,_,e⟩ := formula_97 ((Sylvester.posDef_pull _ hj).mpr ha)
  have he : pull A (J*B) = 1 := (pull_mul ..).trans e
  rw [normal_gram e,normal_gram he,back_mul,back_mul]

theorem metricHodge_pull (ha : A.PosDef) (hj : J.det ≠ 0) (v : Alg n) :
    metricHodge (pull A J) (back J v) = back J (metricHodge A v) := by
  obtain ⟨B,hb,e⟩ := formula_97 ((Sylvester.posDef_pull _ hj).mpr ha)
  have he : pull A (J*B) = 1 := (pull_mul ..).trans e
  apply back_injective hb
  rw [normal_star e,back_mul,back_mul,normal_star he]

theorem metric_isometry (ha : A.PosDef) (v w : Alg n) :
    metricGram A (metricHodge A v) (metricHodge A w) = metricGram A v w := by
  obtain ⟨B,_,e⟩ := formula_97 ha
  rw [normal_gram e,normal_gram e,normal_star e,normal_star e,gram_hodge]

theorem metricHodge_bar (ha : A.PosDef) (v : Alg n) :
    metricHodge A (barAlg n v) = barAlg n (metricHodge A v) := by
  obtain ⟨B,hb,e⟩ := formula_97 ha
  apply back_injective hb
  rw [normal_star e,back_bar,back_bar,normal_star e,hodge_bar]

def inverseStar (A : Mat n) : Module.End ℂ (Alg n) :=
  metricHodge A * metricHodge A * metricHodge A

theorem inverse_apply (A : Mat n) (v : Alg n) :
    inverseStar A v = metricHodge A (metricHodge A (metricHodge A v)) := rfl

theorem right_inverse (ha : A.PosDef) (v : Alg n) :
    metricHodge A (inverseStar A v) = v := by
  obtain ⟨B,hb,e⟩ := formula_97 ha
  apply back_injective hb
  simp only [inverse_apply,normal_star e,hodge_four]

theorem left_inverse (ha : A.PosDef) (v : Alg n) :
    inverseStar A (metricHodge A v) = v := right_inverse ha v

def starEquiv (ha : A.PosDef) : Alg n ≃ₗ[ℂ] Alg n where
  toLinearMap := metricHodge A
  invFun := inverseStar A
  left_inv := left_inverse ha
  right_inv := right_inverse ha

end ANNS.ChapterIII.Bidegree.FiberHodge
