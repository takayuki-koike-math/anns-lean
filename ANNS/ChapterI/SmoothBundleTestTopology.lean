module

public import ANNS.ChapterI.SmoothBundleStrictLF

/-! # Independence of all choices in ANNS I.8.16

Changing the coordinate cover preserves the actual section and its support.
The continuous linear equivalences of fixed-support spaces induce a continuous
linear equivalence of the actual LF spaces, for arbitrary compact exhaustions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C D : CoordinateCover (E := E) (r := r) B)

theorem changeCover_mem_compactSections (f : C.compatible) :
    C.changeCover D f ∈ D.compactSections ↔ f ∈ C.compactSections := by
  constructor
  · rintro ⟨K,hK,hf⟩
    exact ⟨K,hK,(C.changeCover_mem_supported D K f).mp hf⟩
  · rintro ⟨K,hK,hf⟩
    exact ⟨K,hK,(C.changeCover_mem_supported D K f).mpr hf⟩

def compactChangeCover : C.compactSections ≃ₗ[ℂ] D.compactSections :=
  (C.changeCover D).toLinearEquiv.ofSubmodules C.compactSections D.compactSections (by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact (C.changeCover_mem_compactSections D g).mpr hg
    · intro hf
      obtain ⟨g,rfl⟩ := (C.changeCover D).surjective f
      exact ⟨g,(C.changeCover_mem_compactSections D g).mp hf,rfl⟩)

/-- Changing a trivializing cover is a continuous linear isomorphism of LF spaces. -/
def testSpaceChangeCoverSame (K : CompactExhaustion M) : C.TestSpace K ≃L[ℂ] D.TestSpace K where
  toLinearEquiv := C.compactChangeCover D
  continuous_toFun := by
    apply (C.testSpace_continuous_iff K (W := D.TestSpace K)
      (C.compactChangeCover D).toLinearMap).mpr
    intro n
    exact (D.stageInclusion K n).continuous.comp (C.supportedChangeCover D (K n)).continuous
  continuous_invFun := by
    apply (D.testSpace_continuous_iff K (W := C.TestSpace K)
      (C.compactChangeCover D).symm.toLinearMap).mpr
    intro n
    exact (C.stageInclusion K n).continuous.comp (C.supportedChangeCover D (K n)).symm.continuous

/-- I.8.16: both coordinate covers and compact exhaustions may be changed. -/
def testSpaceChangeCover (K L : CompactExhaustion M) : C.TestSpace K ≃L[ℂ] D.TestSpace L :=
  (C.testSpaceChangeCoverSame D K).trans (D.changeExhaustion K L)

theorem testSpaceChangeCover_preserves_section (K L : CompactExhaustion M) (f : C.TestSpace K) :
    D.glue (C.testSpaceChangeCover D K L f).val = C.glue f.val :=
  C.changeCover_preserves_section D f.val

end ANNS.SmoothBundle.CoordinateCover
