module

public import ANNS.ChapterI.EllipticWindowPair

/-! # Smoothness of L² defect representatives in local frames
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n μ)
variable [T2Space M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable (L : C.compactSections →ₗ[ℂ] ℂ) {m : ℕ} (Q : C.DifferentialOperator m)

include hμ in
theorem defect_local (hg : C.SmoothHermitian g) (hb : C.IntegrallyBounded g L (μ := μ))
    (hm : 0 < m) (hell : C.IsElliptic Q) (he : C.ShiftKernel Q L) (x : M) :
    ∃ (s : C.compatible) (U : Set M),IsOpen U ∧ x ∈ U ∧ C.LocalPair g L U s (μ := μ) := by
  obtain ⟨j,hj⟩ := C.covers x
  have hy := (C.chart j).map_source hj
  obtain ⟨K,hK,hx,hk⟩ := exists_compact_between isCompact_singleton (C.chart j).open_target
    (singleton_subset_iff.mpr hy)
  obtain ⟨u,hu⟩ := C.represent_window g hμ j ⟨K,hK⟩ hk L hg hb
  obtain ⟨W,ho,hw,b,hb',he'⟩ := C.smooth_defect Q L j hm hell he hk (hx (mem_singleton _)) hu
  obtain ⟨s,V,hV,hv,hv',hs⟩ := C.frame_lift g j hg b hb' hj
  let U := V ∩ ((C.chart j).source ∩ (C.chart j) ⁻¹' (W ∩ interior K))
  have hU : IsOpen U := hV.inter ((C.chart j).isOpen_inter_preimage (ho.inter isOpen_interior))
  refine ⟨s,U,hU,⟨hv,hj,hw,hx (mem_singleton _)⟩,?_⟩
  intro t ht
  have ht' : C.InChart j K t.val := by
    intro z hz
    exact ht.zero_outside fun hp ↦
      hz ⟨_,interior_subset hp.2.2.2,(C.chart j).left_inv hp.2.1⟩
  rw [hu t ht',C.paired_inChart g hμ j hg hk hK s t.val ht']
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [he' a] with y hy'
  by_cases hy : y ∈ (C.chart j).target
  · by_cases h : (C.chart j).symm y ∈ U
    · have hw' : C.chart j ((C.chart j).symm y) ∈ W := h.2.2.1
      have ht'' := hs _ h.1 a
      rw [(C.chart j).right_inv hy] at hw' ht''
      rw [hy' hw',ht'']
    · have hz := C.coordinate_glue t.val j hy
      rw [ht.zero_outside h,map_zero] at hz
      have hz' : C.coordinateValue t.val j y = 0 := hz.symm
      simp [hz']
  · have hz : C.coordinateValue t.val j y a = 0 := (t.val.val j a).property.2 y hy
    rw [hz,mul_zero,mul_zero]

end ANNS.SmoothBundle.CoordinateCover
