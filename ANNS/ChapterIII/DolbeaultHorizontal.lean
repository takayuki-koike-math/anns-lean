module

public import ANNS.ChapterIII.DolbeaultGrothendieckCharts

/-! # ANNS III.2.114. The closedness equation for (p,0)-forms holds coefficientwise -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Bidegree.FiberHodge TensorProduct Positivity
variable {M N B : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup B] [Module ℂ B]

theorem component_map (L : M →ₗ[ℂ] N) (d : Alg n →ₗ[ℂ] ℂ) (u : Field M n) :
    component d (TensorProduct.map L LinearMap.id u) = L (component d u) := by
  induction u using TensorProduct.inductionOn with
  | tmul x v => rw [map_tmul,LinearMap.id_apply,component_pure,component_pure,map_smul]
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

theorem no_anti (i : Fin n) (J : Index p n) (K : Index 0 n) :
    ca i (monomial J K) = 0 := by
  rw [indexed,ca_through,ca_letters]
  simp

theorem contraction_dbar (D : Fin n → Module.End ℂ M) (i : Fin n)
    {u : Field M n} (hu : u ∈ forms M n p 0) :
    TensorProduct.map LinearMap.id (ca i) (derive .anti D u) =
      TensorProduct.map (D i) LinearMap.id u := by
  rw [← formula_93 hu]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
  rw [derive_simple,map_sum,Finset.sum_eq_single i]
  · rw [map_tmul,LinearMap.id_apply,← ea_mul,ca_ea,no_anti,map_zero,ite_eq_left rfl,sub_zero,
      map_tmul,LinearMap.id_apply]
  · intro j _ hj
    rw [map_tmul,← ea_mul,ca_ea,no_anti,map_zero,ite_eq_right hj.symm,sub_zero,tmul_zero]
  simp

theorem closed_component (D : Fin n → Module.End ℂ M) {u : Field M n}
    (hu : u ∈ forms M n p 0) (hc : derive .anti D u = 0)
    (d : Alg n →ₗ[ℂ] ℂ) (i : Fin n) : D i (component d u) = 0 := by
  rw [← component_map,← contraction_dbar D i hu,hc,map_zero,map_zero]

end ANNS.ChapterIII.LocalDolbeault
