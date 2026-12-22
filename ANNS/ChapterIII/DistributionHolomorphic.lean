module

public import ANNS.ChapterIII.ComplexWeyl
public import ANNS.ChapterIII.SmoothCoefficientCurrent
public import ANNS.ChapterIII.LocalScalarStokes

/-! # ANNS III.2.114. Closed scalar distributions are locally holomorphic functions -/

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

open FiberHodge Plurisubharmonic.PotentialCurrent

theorem weak_leibniz (a : Scalar Ω) (s : Side) (i : Fin n) (φ : Test Ω) :
    (partialOp (direction Ω) s i (byScalar a (includeTest Ω φ))).val =
      fun z ↦ (partialOp (direction Ω) s i a).val z * φ z +
        a.val z * (partialOp (TestOp Ω) s i φ) z := by
  rw [partial_byScalar]
  have he : partialOp (direction Ω) s i (includeTest Ω φ) =
      includeTest Ω (partialOp (TestOp Ω) s i φ) := by
    simp only [partialOp_apply,map_smul,map_add,includeTest_direction]
  rw [he]
  rfl

theorem smoothDistr_partial (a : Scalar Ω) (s : Side) (i : Fin n) :
    partialOp (currentDirection Ω) s i (smoothDistr Ω a) =
      smoothDistr Ω (partialOp (direction Ω) s i a) := by
  apply ContinuousLinearMap.ext
  intro φ
  have he := (partial_integral (byScalar a (includeTest Ω φ)) φ.hasCompactSupport
    φ.tsupport_subset (fun z _ hz ↦ by
      change a.val z * φ z = 0
      rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]) s i).2
  rw [weak_leibniz,integral_add (regular_integrable _
    (coefficient_integrable (partialOp (direction Ω) s i a)) φ)
    (regular_integrable _ (coefficient_integrable a) _)] at he
  rw [transposed,smoothDistr_apply,smoothDistr_apply]
  exact (eq_neg_of_add_eq_zero_left he).symm

theorem cr_iff (a : Scalar Ω) : CR (smoothDistr Ω a) ↔ AnalyticOnNhd ℂ a.val Ω := by
  rw [← WithFrame.annihilates_iff,CR]
  exact forall_congr' fun i ↦ by
    rw [smoothDistr_partial,map_eq_zero_iff _ (smoothDistr_injective Ω)]

theorem CR.holomorphic_near {T : Current Ω} (h : CR T) (hx : x ∈ Ω) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ hi : V ≤ Ω,∃ a : Scalar V,
      AnalyticOnNhd ℂ a.val V ∧ restrictScalar hi T = smoothDistr V a := by
  obtain ⟨V,hv,hi,a,he⟩ := h.restrict_smooth hx
  change restrictScalar hi T = smoothDistr V a at he
  refine ⟨V,hv,hi,a,(cr_iff a).mp ?_,he⟩
  intro i
  rw [← he,← restrict_partial,h i,map_zero]

end ANNS.ChapterIII.LocalDolbeault
