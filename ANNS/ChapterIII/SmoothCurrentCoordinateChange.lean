module

public import ANNS.ChapterIII.SmoothAsCurrent
public import ANNS.ChapterIII.CurrentOverlap
public import ANNS.ChapterIII.TransportRegular

/-! # ANNS III.2.114. The embedding of smooth forms respects distributional changes of coordinates -/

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

open Plurisubharmonic.PotentialCurrent Bidegree.Transport Substitution Jacobian

theorem smoothDistr_integral (a : Scalar Ω) (φ : Test Ω) :
    smoothDistr Ω a φ = ∫ z in (Ω : Set (H n)),a.val z * φ z := by
  rw [smoothDistr_apply]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hz ↦ by
    rw [φ.zero_on_compl hz,Pi.zero_apply,mul_zero])).symm

theorem component_at (d : Alg n →ₗ[ℂ] ℂ) (v : Field (Scalar Ω) n) (z : H n) :
    (component d v).val z = d (evaluate Ω z v) :=
  sample_component (evalScalar Ω z) d v

theorem pull_smooth {F G : H n → H n} (h : Biholomorphic F G U V)
    (u : Field (Scalar V) n) :
    pullCurrent h (asCurrent V u) = asCurrent U ((from_chart h).pullForm u) := by
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul a v =>
    apply component_ext
    intro d
    apply ContinuousLinearMap.ext
    intro φ
    rw [asCurrent,TensorProduct.map_tmul,LinearMap.id_apply,component_current,
      asCurrent,component_map,smoothDistr_integral,smoothDistr_integral,change_variables h]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with y hy
    rw [weightMap_apply h _ _ _ hy,component_at,pullForm_apply _ _ (h.invMap hy),
      evaluate_basic,h.right hy,map_smul,map_smul,smul_eq_mul]
    ring

theorem transport_smooth {m : ℕ} {V' : Opens (H m)} {F : H n → H m} {G : H m → H n}
    (h : Biholomorphic F G U V') (u : Field (Scalar V') m) :
    transport h (asCurrent V' u) = asCurrent U ((from_chart h).pullForm u) := by
  apply action_ext
  intro φ v
  by_cases hn : (U : Set (H n)).Nonempty
  · obtain rfl := h.dimension hn
    rw [transport_action,← pull_smooth h,pullCurrent_action]
  have he : φ = 0 := TestFunction.ext fun z ↦ φ.zero_on_compl fun hz ↦ hn ⟨z,hz⟩
  rw [he,TensorProduct.zero_tmul,map_zero,map_zero]

end ANNS.ChapterIII.LocalDolbeault
