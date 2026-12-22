module

public import ANNS.ChapterIII.MetricLefschetz

/-! # ANNS III.2.106. The Hodge star exchanges the Lefschetz operators in both directions -/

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

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


theorem hodge_up (v : Alg n) : hodge n (L n v) = Λ n (hodge n v) := by
  apply gram_ext
  intro w
  obtain ⟨z,rfl⟩ := (starOp n).surjective w
  rw [starOp_apply,gram_hodge,(lef_adjoint n).symm _ _,← hodge_lower,
    gram_hodge,lef_adjoint]

theorem metric_star_up {A : Mat n} (ha : A.PosDef) (v : Alg n) :
    metricHodge A (wedgeOp A v) = lower A (metricHodge A v) := by
  obtain ⟨B,hb,e⟩ := formula_97 ha
  apply back_injective hb
  rw [normal_star e,normal_L e,normal_lower e,normal_star e,hodge_up]

theorem metric_star_down {A : Mat n} (ha : A.PosDef) (v : Alg n) :
    metricHodge A (lower A v) = wedgeOp A (metricHodge A v) := by
  rw [lower_formula,right_inverse ha]

end ANNS.ChapterIII.Bidegree.FiberHodge
