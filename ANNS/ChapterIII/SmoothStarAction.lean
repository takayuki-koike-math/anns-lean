module

public import ANNS.ChapterIII.SmoothStarField

/-! # ANNS III.2.105. Linearity over smooth functions, bidegrees, and the inverse on local forms -/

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

variable (g : BaseMetric U)

theorem operator_scalar (hp : SmoothSymbol P) (f : Scalar U) (v : Local U) :
    operator g hp (scalar U f * v) = scalar U f * operator g hp v := by
  apply evaluate_ext
  intro x hx
  rw [operator_apply g hp _ hx,wedge_eval,wedge_eval,operator_apply g hp _ hx,
    scalar_eval,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,map_smul]

theorem operator_mul (hp : SmoothSymbol P) (hq : SmoothSymbol Q) :
    operator g (hp.mul hq) = operator g hp * operator g hq := by
  apply LinearMap.ext
  intro v
  apply evaluate_ext
  intro x hx
  rw [mul_apply_eq_comp,operator_apply _ _ _ hx,operator_apply _ _ _ hx,
    operator_apply _ _ _ hx]
  rfl

theorem operator_type {v : Local U} (hv : v ∈ degree U p q) :
    operator g smooth_hodge v ∈ degree U (n-q) (n-p) := by
  apply type_of_evaluate
  intro x hx
  rw [operator_apply _ _ _ hx]
  exact metricHodge_type _ (evaluate_type hv hx)

theorem operator_square {v : Local U} (hv : v ∈ degree U p q) :
    operator g smooth_hodge (operator g smooth_hodge v) = (-1:ℂ)^(p+q) • v := by
  apply evaluate_ext
  intro x hx
  rw [operator_apply _ _ _ hx,operator_apply _ _ _ hx,map_smul]
  exact metricHodge_square (g.pos _ hx) (evaluate_type hv hx)

theorem operator_left (v : Local U) :
    operator g smooth_inverse (operator g smooth_hodge v) = v := by
  apply evaluate_ext
  intro x hx
  rw [operator_apply _ _ _ hx,operator_apply _ _ _ hx,left_inverse (g.pos _ hx)]

theorem operator_right (v : Local U) :
    operator g smooth_hodge (operator g smooth_inverse v) = v := by
  apply evaluate_ext
  intro x hx
  rw [operator_apply _ _ _ hx,operator_apply _ _ _ hx,right_inverse (g.pos _ hx)]

theorem operator_wedge (v : Local U) :
    operator g smooth_lefschetz v = operator g smooth_lefschetz 1 * v := by
  apply evaluate_ext
  intro x hx
  rw [operator_apply _ _ _ hx,wedge_eval,operator_apply _ _ _ hx,wedgeOp_apply,wedgeOp_apply,
    show evaluate U x 1 = 1 from map_one (ev ⟨x,hx⟩),mul_one]

end ANNS.ChapterIII.Bidegree.FiberHodge
