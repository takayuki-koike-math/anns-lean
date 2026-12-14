module

public import ANNS.ChapterI.ManifoldOpenPartitions

/-! # Smooth cutoffs equal to one near a compact subset of an open manifold

The cutoff is constructed from mathlib's partition of unity for U and the
complement of K. It is smooth on the whole manifold, is one near every point
of K, and vanishes near every point outside U. No extension theorem is input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldOpenPartitions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]

structure CompactCutoff (U : Opens M) (K : Compacts M) where
  weight : M → ℂ
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ weight
  one_near : ∀ x ∈ K,weight=ᶠ[𝓝 x] 1
  zero_away : ∀ x ∉ U,weight=ᶠ[𝓝 x] 0

def compactCutoff (U : Opens M) (K : Compacts M) (hKU : (K : Set M) ⊆ U) :
    CompactCutoff (E := E) U K := by
  let V : Opens M := ⟨(K : Set M)ᶜ,K.isCompact.isClosed.isOpen_compl⟩
  have hcover : U ⊔ V=⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ K
    · exact Or.inl (hKU hx)
    · exact Or.inr hx
  let P := partition (E := E) U V
  refine ⟨P.left,?_,?_,?_⟩
  · have H := P.left_smooth
    change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ P.left ((U ⊔ V : Opens M) : Set M) at H
    rw [hcover] at H
    exact contMDiffOn_univ.mp H
  · intro x hx
    have hz := P.right_zero x (Or.inl (hKU hx)) (by exact fun h ↦ h hx)
    filter_upwards [hz] with y hy
    have hs := P.sum_one y (by rw [hcover]; trivial)
    change P.right y=0 at hy
    simpa only [hy,add_zero,Pi.one_apply] using hs
  · intro x hx
    exact P.left_zero x (by rw [hcover]; trivial) hx

end ANNS.ManifoldOpenPartitions
