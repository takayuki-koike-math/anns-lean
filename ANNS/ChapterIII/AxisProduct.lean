module

public import ANNS.ChapterIII.LinearParamCurrent

/-! # ANNS III.2.101. Both orders of the transverse intersection as top-degree currents, with the local construction of Remark III.2.100 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 512000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

theorem measurable (j : Fin 2) : MeasurableEmbedding (embed j) :=
  (Function.LeftInverse.isClosedEmbedding (f := project j) (g := embed j)
    (project_embed j) (project j).continuous (embed j).continuous).measurableEmbedding

def weightedAxis (j : Fin 2) :=
  (param j).integration (measurable j) (g := realValue (logCoord j)) (pull_potential j).integrable

theorem weighted_axis_type (j : Fin 2) :
    weightedAxis j ∈ forms (Current plane) 2 1 1 :=
  (param j).integration_type _ _

def product (j : Fin 2) :=
  d (currentDirection plane) (dc (currentDirection plane) (weightedAxis j))

theorem product_eq (j : Fin 2) :
    product j = scale • dd (weightedAxis j) := by
  rw [product,ddc_currents,Frame.dd,smul_smul,scale,div_eq_mul_inv,mul_comm]

theorem product_type (j : Fin 2) :
    product j ∈ forms (Current plane) 2 2 2 := by
  rw [product_eq]
  exact Submodule.smul_mem _ _ (dd_type (weighted_axis_type _))

theorem action_product (j : Fin 2) (φ : Test plane) :
    action plane (product j) (φ ⊗ₜ[ℂ] 1) = φ 0 := by
  rw [product_eq,map_smul,LinearMap.smul_apply,dd_apply (weighted_axis_type _),
    weightedAxis,ProperParam.integration_action,smul_eq_mul,evaluation]

variable {B : Set (H 2)} {D : Opens (H 2)}

theorem local_product (j : Fin 2) (hc : IsCompact B) (hs : (D : Set (H 2)) ⊆ B)
    (η : Field (Test D) 2) :
    action D (scale • (((param j).family hc (subset_univ B)).wedge D
      ((param j).admissible hc (subset_univ B) (pull_potential j)))) η =
        action plane (product j) (push (Ω := D) (U := plane) (hs.trans (subset_univ B)) η) := by
  have e := (param j).compact_dd (u := logCoord j) (U := D)
    (measurable j) hc (subset_univ B) hs (pull_potential j) η
  rw [product_eq,weightedAxis,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
  rw [e]

theorem local_value (j : Fin 2) (hc : IsCompact B) (hs : (D : Set (H 2)) ⊆ B)
    (φ : Test D) :
    action D (scale • (((param j).family hc (subset_univ B)).wedge D
      ((param j).admissible hc (subset_univ B) (pull_potential j))))
        (φ ⊗ₜ[ℂ] 1) = φ 0 := by
  rw [local_product _ hc hs,push,TensorProduct.map_tmul,LinearMap.id_apply,action_product]
  exact congrFun (extend_eq (le_top : D ≤ plane) φ) 0

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
