module

public import ANNS.ChapterI.SobolevAdjointTests

/-! # The same smooth kernel and image in equivalent Hilbert metrics

The smooth range is exactly the inverse image of the realized Hilbert
range. Kernel projection uses smoothness only at exponent zero.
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

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

theorem hilbertKernel_eq (hr : C.SobolevSmoothRegularity P Q) :
    (C.hilbertRealization P e Q).ker =
    Q.map.ker.map (e.toLinearEquiv.toLinearMap.comp (C.sobolevInclusion P 0)) := by
  unfold hilbertRealization
  rw [realization_kernel _ _ (C.hilbertDomainMap_injective P e m)]
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h : C.differentialSobolev P Q 0 u = C.sobolevInclusion P 0 0 := by
      apply e.injective
      rw [map_zero,map_zero]
      exact hu
    obtain ⟨g,hg,hQ⟩ := hr u 0 h
    refine ⟨g,hQ,?_⟩
    subst u
    exact (C.hilbertDomainMap_smooth P e m g).symm
  · rintro ⟨g,hg,rfl⟩
    refine ⟨C.sobolevInclusion P (0+m) g,?_,C.hilbertDomainMap_smooth P e m g⟩
    change C.hilbertDifferential P e Q _ = 0
    rw [hilbertDifferential_smooth,show Q.map g = 0 from hg,map_zero,map_zero]

theorem hilbertRange_iff (hr : C.SobolevSmoothRegularity P Q) (f : C.compatible) :
    f ∈ Q.map.range ↔ e (C.sobolevInclusion P 0 f) ∈ (C.hilbertRealization P e Q).toFun.range := by
  unfold hilbertRealization
  rw [realization_range _ _ (C.hilbertDomainMap_injective P e m),
    C.differentialSmooth_range_iff P Q hr]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,congrArg e hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,e.injective hu⟩

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem smooth_kernel_complement_closed :
    IsClosed {f : C.compatible | ∀ g ∈ Q.map.ker,
      inner ℂ (e (C.sobolevInclusion P 0 g)) (e (C.sobolevInclusion P 0 f)) = 0} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_const.inner (e.continuous.comp
      (C.sobolevInclusionCLM P 0).continuous)) continuous_const

end ANNS.SmoothBundle.CoordinateCover
