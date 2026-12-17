module

public import ANNS.ChapterIII.EvaluatedAdjoint
public import ANNS.ChapterIII.MetricExteriorAgreement

/-! # ANNS III.2.20. Change of real tangent coordinates in each (1,1) entry. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

theorem evalTwo_pull (h : Substitution F U V) (hd : n = m) (z : U)
    (v w : H n) {T : Local V} (ht : T ∈ degree V 1 1) :
    evalTwo z v w (pull h T) =
      evalTwo (U := V) ⟨_,h.map z.property⟩ (fderiv ℝ F z v) (fderiv ℝ F z w) T := by
  subst m
  let b := evaluate V (F z) T
  have he : ofType 1 1 b := evaluate_type ht (h.map z.property)
  change realize11 (evaluate U z (h.pullForm _)) _ =
    realize11 b ![fderiv ℝ F z v,fderiv ℝ F z w]
  rw [h.pullForm_apply _ z.property]
  generalize hb : evaluate V (F z) T = c
  have e : b = c := hb
  rw [← e,← recover11 he]
  have E := realize11_back (fun _ ↦ ComplexGeometry.Fundamental.read b)
    (h.analytic _ z.property).differentiableAt
  rw [E,realize11_ppForm (fun _ ↦ ComplexGeometry.Fundamental.read b) (F z),
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg (NormalCoordinates.form _ _) (funext fun i ↦ by fin_cases i <;> rfl)

theorem evalMatrix_pull (h : Substitution F U V) (hd : n = m) (z : U)
    (v w : H n) {T : Square V r} (ht : Typed 1 1 T) :
    evalMatrix z v w (pullM h r T) =
      evalMatrix (U := V) ⟨_,h.map z.property⟩ (fderiv ℝ F z v) (fderiv ℝ F z w) T :=
  Matrix.ext fun i j ↦ evalTwo_pull h hd z v w (ht i j)

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
