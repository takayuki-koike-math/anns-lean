module

public import ANNS.ChapterIII.CoefficientDifferentiation

/-! # ANNS III.2.106. First derivatives before exterior multiplication on mixed forms -/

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


def delta (U : Opens (H n)) (s : Side) (i : Fin n) (x : H n) : Local U →ₗ[ℂ] Alg n :=
  (evaluate U x).comp (TensorProduct.map (partialOp (direction U) s i) LinearMap.id)

theorem delta_pure (s : Side) (i : Fin n) (f : Scalar U) (v : Alg n) (x : H n) :
    delta U s i x (f ⊗ₜ[ℂ] v) = (partialOp (direction U) s i f).val x • v := by
  rw [delta,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,evaluate_basic]

theorem delta_component (s : Side) (i : Fin n) (l : Alg n →ₗ[ℂ] ℂ) (u : Local U) (x : H n) :
    l (delta U s i x u) =
      (partialOp (direction U) s i (Bidegree.component l u)).val x := by
  induction u using TensorProduct.inductionOn with
  | tmul f v =>
    rw [delta_pure,map_smul,component_pure,map_smul]
    exact mul_comm _ _
  | add v w hv hw =>
    rw [map_add,map_add,hv,hw,map_add,map_add]
    rfl

theorem delta_sum (s : Side) (u : Local U) (x : H n) :
    evaluate U x (onForms U s u) = ∑ i,basisGen s i * delta U s i x u := by
  induction u using TensorProduct.inductionOn with
  | tmul f v =>
    simp only [onForms,derivative,derive_simple,map_sum,evaluate_basic,delta_pure,mul_smul_comm]
  | add v w hv hw =>
    simp only [map_add,hv,hw,mul_add,Finset.sum_add_distrib]

theorem scalar_stationary {f a : Scalar U} {b : H n → ℂ} (hx : x ∈ U)
    (he : a.val =ᶠ[𝓝 x] (fun z ↦ f.val z * b z))
    (hb : HasFDerivAt b (0 : H n →L[ℝ] ℂ) x) (s : Side) (i : Fin n) :
    (partialOp (direction U) s i a).val x =
      (partialOp (direction U) s i f).val x * b x := by
  have H (d : H n) : (direction U d a).val x = (direction U d f).val x * b x := by
    change (dirValue U d a).val x = (dirValue U d f).val x * b x
    rw [dirValue_eq a _ hx,dirValue_eq f _ hx,he.fderiv_eq]
    rw [fderiv_fun_mul (scalar_diff f hx) hb.differentiableAt,hb.fderiv]
    simp [mul_comm]
  change (1/2:ℂ) * ((direction U (OneOne.e i) a).val x +
    phaseD s * (direction U (I • OneOne.e i) a).val x) =
    (1/2:ℂ) * ((direction U (OneOne.e i) f).val x +
    phaseD s * (direction U (I • OneOne.e i) f).val x) * b x
  rw [H,H]
  ring

end ANNS.ChapterIII.Bidegree.FiberHodge
