module

public import ANNS.ChapterIII.DolbeaultHorizontal
public import ANNS.ChapterIII.DistributionHolomorphic

/-! # ANNS III.2.114. Embedding smooth forms into currents as a map of differential complexes -/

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

open Positivity TensorProduct Plurisubharmonic.PotentialCurrent WithFrame

def asCurrent (Ω : Opens (H n)) :
    Field (Scalar Ω) n →ₗ[ℂ] Field (Current Ω) n :=
  TensorProduct.map (smoothDistr Ω) LinearMap.id

theorem asCurrent_injective (Ω : Opens (H n)) : Injective (asCurrent Ω) := by
  intro u v h
  apply component_ext
  intro d
  apply smoothDistr_injective
  rw [← component_map,← component_map]
  exact congrArg (component d) h

theorem asCurrent_type {u : Field (Scalar Ω) n} (h : u ∈ forms (Scalar Ω) n p q) :
    asCurrent Ω u ∈ forms (Current Ω) n p q := map_coefficients _ h

theorem asCurrent_derivative (s : Side) (u : Field (Scalar Ω) n) :
    onCurrents Ω s (asCurrent Ω u) = asCurrent Ω (onForms Ω s u) := by
  induction u using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [asCurrent,onCurrents,onForms,derivative,map_tmul,LinearMap.id_apply,
      derive_simple,map_sum,smoothDistr_partial]
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

theorem asCurrent_times (a : Scalar Ω) (u : Field (Scalar Ω) n) :
    currentField a (asCurrent Ω u) = asCurrent Ω (times a u) := by
  induction u using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [asCurrent,currentField,map_tmul,LinearMap.id_apply,times_pure,smoothDistr_mul]
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

theorem asCurrent_res (h : U ≤ Ω) (u : Field (Scalar Ω) n) :
    restrict h (asCurrent Ω u) = asCurrent U (restrictSmooth h u) := by
  induction u using TensorProduct.inductionOn with
  | tmul b v =>
    change restrictScalar h (smoothDistr Ω b) ⊗ₜ[ℂ] v = smoothDistr U (regionMap h b) ⊗ₜ[ℂ] v
    rw [smoothDistr_restrict]
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

end ANNS.ChapterIII.LocalDolbeault
