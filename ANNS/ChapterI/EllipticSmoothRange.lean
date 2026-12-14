module

public import ANNS.ChapterI.EllipticRegularity
public import ANNS.ChapterI.SobolevHilbertDecomposition

/-! # ANNS I.8.32 — the exact smooth range without a symmetry hypothesis

The adjoint hypothesis only enters the direct sum assertion.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
variable [CompactSpace M]

include P in
theorem elliptic_smoothRange_closed (hm : 0 < m) (h : C.IsElliptic Q) :
    IsClosed (Q.map.range : Set C.compatible) :=
  C.differentialSmooth_range_closed P Q (C.elliptic_smoothRegularity P Q hm h)
    (C.differentialSobolev_closedRange P Q hm (C.elliptic_smoothEstimate P Q hm h 0))

theorem elliptic_smoothRange (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) (f : C.compatible) :
    f ∈ Q.map.range ↔
      C.sobolevInclusion P k f ∈ (C.differentialRealization P Q k).toFun.range := by
  unfold differentialRealization
  rw [EllipticEstimate.realization_range _ _ (C.sobolevLower_injective P _)]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨C.sobolevInclusion P (k+m) g,C.differentialSobolev_inclusion P Q k g⟩
  · rintro ⟨u,hu⟩
    obtain ⟨g,_,hg⟩ := C.elliptic_regular_all P Q hm h k _ _ hu
    exact ⟨g,hg⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

theorem elliptic_hilbert_decomposition (hm : 0 < m) (h : C.IsElliptic Q)
    (hs : (C.hilbertRealization P e Q).adjoint = C.hilbertRealization P e Q) :
    IsClosed (Q.map.range : Set C.compatible) ∧ IsCompl Q.map.ker Q.map.range ∧
      ∀ g ∈ Q.map.ker, ∀ f ∈ Q.map.range,
        inner ℂ (e (C.sobolevInclusion P 0 g)) (e (C.sobolevInclusion P 0 f)) = 0 :=
  C.hilbertSmooth_decomposition P Q e hm (C.elliptic_smoothEstimate P Q hm h 0)
    (C.elliptic_smoothRegularity P Q hm h) hs

end ANNS.SmoothBundle.CoordinateCover
