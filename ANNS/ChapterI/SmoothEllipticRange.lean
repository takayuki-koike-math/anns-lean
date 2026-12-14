module

public import ANNS.ChapterI.SobolevFrechetInclusion
public import ANNS.ChapterI.SobolevOperatorRealization
public import ANNS.ChapterI.EllipticClosedRange

/-! # The native smooth image is the smooth part of the Sobolev range

This proves the topological step in I.8.32 using the actual bundle operator,
the actual Frechet section topology and the constructed Sobolev completion.
The stated regularity and closed-range premises remain explicit: this module
does not assert general geometric elliptic regularity or Rellich compactness.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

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

def SobolevSmoothRegularity : Prop :=
  ∀ (u : C.SobolevSpace P (0+m)) (f : C.compatible),
    C.differentialSobolev P Q 0 u=C.sobolevInclusion P 0 f →
      ∃ g : C.compatible,C.sobolevInclusion P (0+m) g=u ∧ Q.map g=f

variable (hreg : C.SobolevSmoothRegularity P Q)

include hreg in
theorem differentialSmooth_range_iff (f : C.compatible) :
    f ∈ Q.map.range ↔ C.sobolevInclusion P 0 f ∈ (C.differentialSobolev P Q 0).range := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨C.sobolevInclusion P (0+m) g,C.differentialSobolev_inclusion P Q 0 g⟩
  · rintro ⟨u,hu⟩
    obtain ⟨g,_,hg⟩ := hreg u f hu
    exact ⟨g,hg⟩

include hreg in
theorem differentialSmooth_range_closed
    (hr : IsClosed ((C.differentialSobolev P Q 0).range : Set (C.SobolevSpace P 0))) :
    IsClosed (Q.map.range : Set C.compatible) := by
  have he : (Q.map.range : Set C.compatible)=
      (C.sobolevInclusionCLM P 0) ⁻¹' ((C.differentialSobolev P Q 0).range : Set (C.SobolevSpace P 0)) :=
    Set.ext (C.differentialSmooth_range_iff P Q hreg)
  rw [he]
  exact hr.preimage (C.sobolevInclusionCLM P 0).continuous

include hreg in
theorem differentialSmooth_range_closed_of_estimate
    (hcompact : IsCompactOperator (C.sobolevLower P (k := 0) (l := 0+m) (Nat.zero_le _)))
    {c : ℝ} (hc : 0 ≤ c)
    (hest : EllipticEstimate.Estimate (C.sobolevLower P (k := 0) (l := 0+m) (Nat.zero_le _))
      (C.differentialSobolev P Q 0) c) : IsClosed (Q.map.range : Set C.compatible) :=
  C.differentialSmooth_range_closed P Q hreg
    (EllipticEstimate.range_closed _ _ (C.sobolevLower_injective P _) hcompact hc hest)

include hreg in
theorem differentialSmooth_kernel_lift (u : (C.differentialSobolev P Q 0).ker) :
    ∃ g : Q.map.ker,C.sobolevInclusion P (0+m) g.val=u.val := by
  have hu : C.differentialSobolev P Q 0 u.val=C.sobolevInclusion P 0 0 := by
    rw [map_zero]
    exact u.property
  obtain ⟨g,hg,hQg⟩ := hreg u.val 0 hu
  exact ⟨⟨g,hQg⟩,hg⟩

end ANNS.SmoothBundle.CoordinateCover
