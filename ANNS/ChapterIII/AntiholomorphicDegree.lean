module

public import ANNS.ChapterIII.InsertionSigns
public import ANNS.ChapterIII.BladeBidegree
public import ANNS.ChapterIII.Formula93

/-! # ANNS III.2.114. The homotopy lowers precisely the antiholomorphic degree -/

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

theorem map_coefficients (A : M →ₗ[ℂ] N) {u : Field M n} (hu : u ∈ forms M n p q) :
    TensorProduct.map A (LinearMap.id : Module.End ℂ (Alg n)) u ∈ forms N n p q := by
  rw [← formula_93 hu]
  simp only [map_sum,map_tmul,LinearMap.id_apply]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦ pure_mem _ _ _

theorem contract_degree (i : Fin n) (A : M →ₗ[ℂ] N) {u : Field M n}
    (hu : u ∈ forms M n p (q+1)) :
    TensorProduct.map A (ca i) u ∈ forms N n p q := by
  rw [← formula_93 hu]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun J _ ↦ Submodule.sum_mem _ fun K _ ↦ ?_
  rw [map_tmul,indexed,ca_through,ca_letters,tmul_smul]
  apply Submodule.smul_mem
  rw [Finset.mul_sum,TensorProduct.tmul_sum]
  apply Submodule.sum_mem
  intro k _
  split
  · rw [mul_smul_comm,tmul_smul,deleted]
    exact Submodule.smul_mem _ _ (pure_mem _ _ _)
  · simp

end ANNS.ChapterIII.LocalDolbeault
