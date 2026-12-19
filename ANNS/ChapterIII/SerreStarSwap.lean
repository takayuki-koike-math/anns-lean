module

public import ANNS.ChapterIII.MetricStarChange
public import ANNS.ChapterIII.GramConjugation

/-! # ANNS III.2.121. Switching the metric star between the paired factors -/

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

theorem metricGram_bar {A : Mat n} (ha : A.PosDef) (v w : Alg n) :
    metricGram A (barAlg n v) (barAlg n w) = metricGram A w v := by
  obtain ⟨B,_,e⟩ := formula_97 ha
  rw [normal_gram e,normal_gram e,back_bar,back_bar,gram_bar,gram_symm (back B w)]

theorem conjugate_star_product {A : Mat n} (ha : A.PosDef) (hv : ofType p q v)
    (hw : ofType p q w) :
    barAlg n (metricHodge A v) * w = metricHodge A w * barAlg n v := by
  rw [← metricHodge_bar ha,metricHodge_wedge A hw hv]
  have h := metricHodge_wedge A (conjugate_type hv) (conjugate_type hw)
  rwa [barAlg_twice,metricGram_bar ha] at h

end ANNS.ChapterIII.Bidegree.FiberHodge
