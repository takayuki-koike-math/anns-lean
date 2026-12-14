module

public import ANNS.ChapterI.SmoothSliceEmbedding

/-! # A local coordinate criterion for a horizontal immersion -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothModels

variable {E H Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace E Y] [ChartedSpace (E × H) Z]
    [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℝ,E × H) ∞ Z]

theorem horizontal_at (g : Y → Z) (y : Y) (a : OpenPartialHomeomorph Y E)
    (b : OpenPartialHomeomorph Z (E × H))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ Y)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ,E × H) ∞ Z)
    (hy : y ∈ a.source) (w : H)
    (he : ∀ᶠ x in 𝓝 y, g x ∈ b.source ∧ b (g x)=(a x,w)) :
    Manifold.IsImmersionAtOfComplement H 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞ g y := by
  let A := a.restr {x | g x ∈ b.source ∧ b (g x)=(a x,w)}
  have hm : y ∈ A.source := ⟨hy,mem_interior_iff_mem_nhds.mpr he⟩
  have hc (x : Y) (hx : x ∈ A.source) : g x ∈ b.source ∧ b (g x)=(A x,w) :=
    interior_subset hx.2
  let B := b.transHomeomorph (Homeomorph.subRight ((0 : E),w))
  have hA : A ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ Y :=
    A.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas ha).mono fun _ hx ↦ hx.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas ha).mono fun _ hx ↦ hx.1)
  have hB : B ∈ IsManifold.maximalAtlas 𝓘(ℝ,E × H) ∞ Z :=
    B.mem_maximalAtlas_of_contMDiffOn
      ((contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hb))
      ((contMDiffOn_symm_of_mem_maximalAtlas hb).comp
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn (fun _ h ↦ h))
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.refl ℝ (E × H)) A B hm (hc y hm).1 hA hB
    (fun _ hx ↦ (hc _ hx).1) ?_
  intro z hz
  have ht : z ∈ A.target := by simpa only [mfld_simps] using hz
  change b (g (A.symm z)) - ((0 : E),w)=(z,0)
  rw [(hc _ (A.map_target ht)).2,A.right_inv ht]
  exact Prod.ext (sub_zero z) (sub_self w)

end ANNS.SmoothModels
