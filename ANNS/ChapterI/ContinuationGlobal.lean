module

public import ANNS.ChapterI.ContinuationIntrinsic

/-! # ANNS I.8.65 — weak unique continuation on a preconnected manifold for arbitrary bundle rank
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
open EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (Q : C.DifferentialOperator 2)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [PreconnectedSpace M]

theorem unique_continuation (h : C.NegativeScalarSymbol Q) {s : C.compatible}
    (he : Q.map s = 0) {x : M} (hx : ∀ᶠ y in 𝓝 x,C.glue s y = 0) : s = 0 := by
  have h₀ : ∀ y,C.glue s y = 0 := by
    refine UniqueContinuation.propagate_global (E := Fin n → ℝ) (F := Fin r → ℂ)
      (p := fun y ↦ C.glue s y = 0) ?_ hx
    intro y
    obtain ⟨j,hj⟩ := C.covers y
    refine ⟨C.chart j,C.coordinateValue s j,hj,?_,C.propagates_chart Q h he j⟩
    intro z hz
    constructor
    · intro hzero
      have ha := C.coordinate_glue s j ((C.chart j).map_source hz)
      rw [(C.chart j).left_inv hz,hzero,map_zero] at ha
      exact ha.symm
    · intro hzero
      change C.glue s z = 0
      rw [C.glue_eq s j hz]
      change (C.trivialization j).symmₗ ℂ z (C.coordinateValue s j (C.chart j z)) = _
      rw [hzero,map_zero]
  apply C.glue_injective
  funext y
  exact (h₀ y).trans (map_zero (C.globalEvaluation y)).symm

theorem unique_of_eq_on_open (h : C.NegativeScalarSymbol Q) {s t : C.compatible}
    (he : Q.map s = Q.map t) {U : Set M} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ x ∈ U,C.glue s x = C.glue t x) : s = t := by
  obtain ⟨x,hx⟩ := hn
  apply sub_eq_zero.mp
  refine C.unique_continuation Q h (s := s-t) (by rw [map_sub,he,sub_self]) (x := x) ?_
  filter_upwards [ho.mem_nhds hx] with y hy
  change C.globalEvaluation y (s-t) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (hu y hy)

end ANNS.SmoothBundle.CoordinateCover
