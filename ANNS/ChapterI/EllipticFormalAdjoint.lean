module

public import ANNS.ChapterI.EllipticFrameRegularity
public import ANNS.ChapterI.EllipticSmoothRange

/-! # From formal symmetry to the actual adjoint and the smooth orthogonal sum

The frame formula only describes the Hilbert product on smooth sections.
No condition on the domain of the adjoint is required.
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

variable {U K : Set (Chart n)} {ψ : Fin r → ℕ → Chart n → ℂ}
    {D : Chart n → Fin r → Fin r → ℂ} [T2Space M]

variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

variable [CompactSpace M]

variable [CompleteSpace H]

theorem elliptic_hilbert_selfAdjoint (hm : 0 < m) (h : C.IsElliptic Q)
    (hF : C.HasFrameFormula P e)
    (hs : ∀ f g, inner ℂ (e (C.sobolevInclusion P 0 (Q.map f))) (e (C.sobolevInclusion P 0 g)) =
      inner ℂ (e (C.sobolevInclusion P 0 f)) (e (C.sobolevInclusion P 0 (Q.map g)))) :
    (C.hilbertRealization P e Q).adjoint = C.hilbertRealization P e Q := by
  apply (C.hilbertAdjoint_criterion P Q e hm (C.elliptic_smoothEstimate P Q hm h 0) hs).mpr
  intro y hy
  obtain ⟨f,rfl⟩ := C.elliptic_weak_kernel_smooth P Q e hm h hF y hy
  exact ⟨_,C.hilbertDomainMap_smooth P e m f⟩

theorem elliptic_hilbert_formal_decomposition (hm : 0 < m) (h : C.IsElliptic Q)
    (hF : C.HasFrameFormula P e)
    (hs : ∀ f g, inner ℂ (e (C.sobolevInclusion P 0 (Q.map f))) (e (C.sobolevInclusion P 0 g)) =
      inner ℂ (e (C.sobolevInclusion P 0 f)) (e (C.sobolevInclusion P 0 (Q.map g)))) :
    IsClosed (Q.map.range : Set C.compatible) ∧ IsCompl Q.map.ker Q.map.range ∧
      ∀ g ∈ Q.map.ker, ∀ f ∈ Q.map.range,
        inner ℂ (e (C.sobolevInclusion P 0 g)) (e (C.sobolevInclusion P 0 f)) = 0 :=
  C.elliptic_hilbert_decomposition P Q e hm h
    (C.elliptic_hilbert_selfAdjoint P Q e hm h hF hs)

end ANNS.SmoothBundle.CoordinateCover
