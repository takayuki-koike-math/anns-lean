module

public import ANNS.ChapterIII.CoefficientDifferentiation

/-! # ANNS III.2.105. The exterior and Dolbeault derivatives depend only on the germ of a form -/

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


theorem partial_zero {f : Scalar U} (hx : x ∈ U) (hf : f.val =ᶠ[𝓝 x] (fun _ ↦ 0))
    (s : Side) (i : Fin n) : (partialOp (direction U) s i f).val x = 0 := by
  have he (v : H n) : (direction U v f).val x = 0 := by
    rw [(direction_eq f v hx).self_of_nhds]
    simp [hf.fderiv_eq]
  change (1/2:ℂ) * ((direction U (OneOne.e i) f).val x +
    phaseD s * (direction U (I • OneOne.e i) f).val x) = 0
  rw [he,he,mul_zero,add_zero,mul_zero]

theorem derived_zero {u : Local U} (hx : x ∈ U)
    (hu : ∀ᶠ z in 𝓝 x, evaluate U z u = 0) (s : Side) :
    evaluate U x (onForms U s u) = 0 := by
  apply (exteriorBasis n).repr.injective
  ext S : 1
  change (exteriorBasis n).coord S (evaluate U x (onForms U s u)) = _
  rw [apply_derived,map_zero]
  apply Finset.sum_eq_zero
  intro i _
  apply partial_zero hx
  filter_upwards [hu] with z hz
  rw [component_eval,hz,map_zero]

theorem exterior_zero {u : Local U} (hx : x ∈ U)
    (hu : ∀ᶠ z in 𝓝 x, evaluate U z u = 0) :
    evaluate U x (d (direction U) u) = 0 := by
  simp only [d,LinearMap.add_apply,map_add,derived_zero hx hu,add_zero]

theorem exterior_congr {u v : Local U} (hx : x ∈ U)
    (hu : ∀ᶠ z in 𝓝 x, evaluate U z u = evaluate U z v) :
    evaluate U x (d (direction U) u) = evaluate U x (d (direction U) v) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  apply exterior_zero hx
  filter_upwards [hu] with z hz
  rw [map_sub,hz,sub_self]

end ANNS.ChapterIII.Bidegree.FiberHodge
