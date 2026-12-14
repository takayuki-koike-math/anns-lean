module

public import ANNS.ChapterI.SobolevKernelComparison
public import ANNS.ChapterI.EllipticGreen

/-! # ANNS I.8.29–33 — a priori estimates imply closed range and finite kernel

The only analytic premise here is the displayed smooth estimate of
I.8.29 at the specified exponent. In particular these consequences need
neither smooth regularity nor symmetry nor a separate compactness input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)


def SmoothEstimateAt (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ f : C.compatible, ‖C.sobolevInclusion P (k+m) f‖ ≤
    c * (‖C.sobolevInclusion P k (Q.map f)‖ + ‖C.sobolevInclusion P k f‖)

variable {k : ℕ}

theorem differentialKernel_finite (hm : 0 < m) (he : C.SmoothEstimateAt P Q k) :
    FiniteDimensional ℂ (C.differentialSobolev P Q k).ker := by
  obtain ⟨c,hc,h⟩ := he
  exact C.differentialKernel_finite_of_compact_estimate P Q k
    (C.sobolevLower_compact P (Nat.lt_add_of_pos_right hm)) hc.le h

theorem smoothKernel_finite_of_estimate (hm : 0 < m) (he : C.SmoothEstimateAt P Q k) :
    FiniteDimensional ℂ Q.map.ker := by
  let : FiniteDimensional ℂ (C.differentialSobolev P Q k).ker :=
    C.differentialKernel_finite P Q hm he
  exact FiniteDimensional.of_injective _ (C.smoothToDifferentialKernel_injective P Q k)

theorem differentialRealization_kernel_finite (hm : 0 < m) (he : C.SmoothEstimateAt P Q k) :
    FiniteDimensional ℂ (C.differentialRealization P Q k).ker := by
  unfold differentialRealization
  rw [EllipticEstimate.realization_kernel _ _ (C.sobolevLower_injective P _)]
  obtain ⟨c,hc,h⟩ := he
  exact EllipticEstimate.finiteDimensional_ambientKernel _ _
    (C.sobolevLower_compact P (Nat.lt_add_of_pos_right hm)) hc.le
    (C.differentialEstimate_extend P Q k h)

theorem differentialSobolev_closedRange (hm : 0 < m) (he : C.SmoothEstimateAt P Q k) :
    IsClosed ((C.differentialSobolev P Q k).range : Set (C.SobolevSpace P k)) := by
  obtain ⟨c,hc,h⟩ := he
  exact EllipticEstimate.range_closed _ _ (C.sobolevLower_injective P _)
    (C.sobolevLower_compact P (Nat.lt_add_of_pos_right hm)) hc.le
    (C.differentialEstimate_extend P Q k h)

theorem differentialRealization_closedRange (hm : 0 < m) (he : C.SmoothEstimateAt P Q k) :
    IsClosed ((C.differentialRealization P Q k).toFun.range : Set (C.SobolevSpace P k)) := by
  unfold differentialRealization
  rw [EllipticEstimate.realization_range _ _ (C.sobolevLower_injective P _)]
  exact C.differentialSobolev_closedRange P Q hm he

theorem differential_complement_estimate (hm : 0 < m) (he : C.SmoothEstimateAt P Q k) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : C.SobolevSpace P (k+m),
      C.sobolevLower P (Nat.le_add_right k m) u ∈ (C.differentialRealization P Q k).kerᗮ →
        ‖u‖ ≤ D * ‖C.differentialSobolev P Q k u‖ := by
  unfold differentialRealization
  rw [EllipticEstimate.realization_kernel _ _ (C.sobolevLower_injective P _)]
  obtain ⟨c,hc,h⟩ := he
  exact EllipticEstimate.complement_coercive _ _ (C.sobolevLower_injective P _)
    (C.sobolevLower_compact P (Nat.lt_add_of_pos_right hm)) hc.le
    (C.differentialEstimate_extend P Q k h)

theorem differential_compactGreen (hm : 0 < m) (he : C.SmoothEstimateAt P Q k) :
    ∃ G : C.SobolevSpace P k →L[ℂ] C.SobolevSpace P k, IsCompactOperator G ∧
      ∀ f ∈ (C.differentialRealization P Q k).toFun.range,
        (G f,f) ∈ (C.differentialRealization P Q k).graph := by
  obtain ⟨c,hc,h⟩ := he
  let j := C.sobolevLower P (Nat.le_add_right k m)
  let D := C.differentialSobolev P Q k
  have hj := C.sobolevLower_injective P (Nat.le_add_right k m)
  have ht := C.sobolevLower_compact P (k := k) (Nat.lt_add_of_pos_right hm)
  have he' := C.differentialEstimate_extend P Q k h
  refine ⟨_,EllipticEstimate.green_compact j D hj ht hc.le he',?_⟩
  intro f hf
  unfold differentialRealization at hf
  rw [EllipticEstimate.realization_range _ _ hj] at hf
  exact EllipticEstimate.green_on_range_graph j D hj ht hc.le he' ⟨f,hf⟩

end ANNS.SmoothBundle.CoordinateCover
