module

public import ANNS.ChapterIII.SmoothStarAction

/-! # ANNS III.2.105. Four natural order-zero symbols and their action on smooth forms -/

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

structure Natural where
  act : ∀ {d : ℕ},Mat d → Module.End ℂ (Alg d)
  smooth : ∀ {d : ℕ},SmoothSymbol (act (d := d))
  transform : ∀ {d : ℕ} {A J : Mat d},A.PosDef → J.det ≠ 0 → ∀ v,
    act (OneOne.pull A J) (back J v) = back J (act A v)

namespace Natural

def star : Natural where
  act := metricHodge
  smooth := smooth_hodge
  transform ha hj := metricHodge_pull ha hj

def unstar : Natural where
  act := inverseStar
  smooth := smooth_inverse
  transform ha hj v := by simp only [inverse_apply,metricHodge_pull ha hj]

def up : Natural where
  act := wedgeOp
  smooth := smooth_lefschetz
  transform _ _ v := by rw [wedgeOp_apply,wedgeOp_apply,map_mul,back_oneOne]

def down : Natural where
  act := lower
  smooth := smooth_lower
  transform ha hj := lower_pull ha hj

variable (F : Natural) (g : BaseMetric U)

def localOp : Module.End ℂ (Local U) := operator g F.smooth

theorem local_apply (v : Local U) (hx : x ∈ U) :
    evaluate U x (F.localOp g v) = F.act (g.m x) (evaluate U x v) :=
  operator_apply g _ _ hx

theorem linear (f : Scalar U) (v : Local U) :
    F.localOp g (scalar U f * v) = scalar U f * F.localOp g v :=
  operator_scalar g _ _ _

def column (r : ℕ) : Module.End ℂ (Column U r) :=
  LinearMap.pi fun i ↦ (F.localOp g).comp (LinearMap.proj i)

theorem column_apply (v : Column U r) (i : Fin r) :
    F.column g r v i = F.localOp g (v i) := rfl

theorem matrix (M : Functions U r r) (v : Column U r) :
    F.column g r (includeM U r M *ᵥ v) = includeM U r M *ᵥ F.column g r v := by
  funext i
  simp only [column_apply,Matrix.mulVec,dotProduct,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ F.linear g (M i j) _

end Natural

end ANNS.ChapterIII.Bidegree.FiberHodge
