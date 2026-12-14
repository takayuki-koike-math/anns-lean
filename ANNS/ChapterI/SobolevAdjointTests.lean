module

public import ANNS.ChapterI.SobolevHilbertRealization

/-! # ANNS I.8.32 and I.8.35 — full adjoint graph on smooth bundle tests

The weak equation uses the original smooth operator. Formal symmetry and
the homogeneous weak-domain criterion suffice for operator self-adjointness.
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
open ANNS.EllipticEstimate

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

theorem hilbertAdjoint_graph (x y : H) :
    (x,y) ∈ (C.hilbertRealization P e Q).adjoint.graph ↔
    ∀ f : C.compatible, inner ℂ (e (C.sobolevInclusion P 0 (Q.map f))) x =
      inner ℂ (e (C.sobolevInclusion P 0 f)) y := by
  unfold hilbertRealization
  rw [adjoint_graph_on_core _ _ _ (C.hilbertDomainMap_injective P e m)
    (C.hilbertDomainMap_dense P e m) (C.sobolevInclusion_dense P (0+m))]
  simp only [hilbertDifferential_smooth,hilbertDomainMap_smooth]

theorem hilbertAdjoint_criterion (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0)
    (hs : ∀ f g, inner ℂ (e (C.sobolevInclusion P 0 (Q.map f))) (e (C.sobolevInclusion P 0 g)) =
      inner ℂ (e (C.sobolevInclusion P 0 f)) (e (C.sobolevInclusion P 0 (Q.map g)))) :
    (C.hilbertRealization P e Q).adjoint = C.hilbertRealization P e Q ↔
      ∀ y, (∀ f, inner ℂ (e (C.sobolevInclusion P 0 (Q.map f))) y = 0) →
        y ∈ range (C.hilbertDomainMap P e m) := by
  obtain ⟨A,hA,ha⟩ := C.hilbertEstimate P e Q he
  have hj := C.hilbertDomainMap_injective P e m
  have hr := range_closed _ _ hj (C.hilbertDomainMap_compact P e hm) hA.le ha
  unfold hilbertRealization
  have h : ∀ f g,
      inner ℂ (C.hilbertDifferential P e Q (C.sobolevInclusion P (0+m) f))
        (C.hilbertDomainMap P e m (C.sobolevInclusion P (0+m) g)) =
      inner ℂ (C.hilbertDomainMap P e m (C.sobolevInclusion P (0+m) f))
        (C.hilbertDifferential P e Q (C.sobolevInclusion P (0+m) g)) := by
    simpa only [hilbertDifferential_smooth,hilbertDomainMap_smooth] using hs
  rw [selfAdjoint_iff_weakKernel _ _ _ hj (C.hilbertDomainMap_dense P e m)
    (C.sobolevInclusion_dense P (0+m)) hr h]
  simp only [hilbertDifferential_smooth]

omit [CompleteSpace H] in
theorem hilbert_complement_estimate (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : C.SobolevSpace P (0+m),
      C.hilbertDomainMap P e m v ∈ (C.hilbertRealization P e Q).kerᗮ →
        ‖v‖ ≤ D * ‖C.hilbertDifferential P e Q v‖ := by
  obtain ⟨A,hA,ha⟩ := C.hilbertEstimate P e Q he
  have hj := C.hilbertDomainMap_injective P e m
  unfold hilbertRealization
  rw [realization_kernel _ _ hj]
  exact complement_coercive _ _ hj (C.hilbertDomainMap_compact P e hm) hA.le ha

end ANNS.SmoothBundle.CoordinateCover
