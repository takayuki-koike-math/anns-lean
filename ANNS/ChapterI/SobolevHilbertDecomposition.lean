module

public import ANNS.ChapterI.SobolevHilbertKernels

/-! # ANNS I.8.32 and I.8.35 — orthogonal direct sum on smooth sections

The kernel and image are complementary as submodules. The proof works
for any equivalent ambient Hilbert metric with self-adjoint realization.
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

theorem hilbertRange_orthogonal
    (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0) (hr : C.SobolevSmoothRegularity P Q)
    (hs : (C.hilbertRealization P e Q).adjoint = C.hilbertRealization P e Q) (f : C.compatible) :
    f ∈ Q.map.range ↔ ∀ g ∈ Q.map.ker,
      inner ℂ (e (C.sobolevInclusion P 0 g)) (e (C.sobolevInclusion P 0 f)) = 0 := by
  have hj := C.hilbertDomainMap_injective P e m
  have hd := realization_dense _ (C.hilbertDifferential P e Q) hj (C.hilbertDomainMap_dense P e m)
  obtain ⟨A,hA,ha⟩ := C.hilbertEstimate P e Q he
  have hc := C.hilbertDomainMap_compact P e hm
  have ht : IsClosed ((C.hilbertRealization P e Q).toFun.range : Set H) := by
    unfold hilbertRealization
    rw [realization_range _ _ hj]
    exact range_closed _ _ hj hc hA.le ha
  rw [C.hilbertRange_iff P Q e hr f,
    Operator.selfAdjoint_range_eq_orthogonal_kernel (C.hilbertRealization P e Q) hd (realization_closed _ _ hj hA.le ha) hs ht,
    C.hilbertKernel_eq P Q e hr,Submodule.mem_orthogonal]
  constructor
  · exact fun h g hg ↦ h _ ⟨g,hg,rfl⟩
  · rintro h _ ⟨g,hg,rfl⟩
    exact h g hg

theorem hilbertSmooth_decomposition
    (hm : 0 < m) (he : C.SmoothEstimateAt P Q 0) (hr : C.SobolevSmoothRegularity P Q)
    (hs : (C.hilbertRealization P e Q).adjoint = C.hilbertRealization P e Q) :
    IsClosed (Q.map.range : Set C.compatible) ∧ IsCompl Q.map.ker Q.map.range ∧
      ∀ g ∈ Q.map.ker, ∀ f ∈ Q.map.range,
        inner ℂ (e (C.sobolevInclusion P 0 g)) (e (C.sobolevInclusion P 0 f)) = 0 := by
  have h := C.hilbertRange_orthogonal P Q e hm he hr hs
  refine ⟨C.differentialSmooth_range_closed P Q hr
    (C.differentialSobolev_closedRange P Q hm he),?_,fun g hg f hf ↦ (h f).mp hf g hg⟩
  let J := e.toLinearEquiv.toLinearMap.comp (C.sobolevInclusion P 0)
  have hi : Injective J := e.injective.comp (C.sobolevInclusion_injective P 0)
  constructor
  · apply Submodule.disjoint_def.mpr
    intro g hg hf
    apply hi
    rw [map_zero]
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp ((h g).mp hf g hg)
  · rw [codisjoint_iff,eq_top_iff]
    intro f _
    let : FiniteDimensional ℂ Q.map.ker := C.smoothKernel_finite_of_estimate P Q hm he
    let : FiniteDimensional ℂ (Q.map.ker.map J) := Module.Finite.map _ _
    obtain ⟨_,⟨g,hg,rfl⟩,y,hy,heq⟩ := (Q.map.ker.map J).exists_add_mem_mem_orthogonal (J f)
    refine Submodule.mem_sup.mpr ⟨g,hg,f-g,(h (f-g)).mpr ?_,add_sub_cancel _ _⟩
    intro u hu
    change inner ℂ (J u) (J (f-g)) = 0
    rw [map_sub,heq,add_sub_cancel_left]
    exact (Submodule.mem_orthogonal _ _).mp hy _ ⟨u,hu,rfl⟩

end ANNS.SmoothBundle.CoordinateCover
