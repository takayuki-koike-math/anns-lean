module

public import ANNS.ChapterI.ProperSmoothGraph

/-! # I.8.66. A change to any finite coordinate representation preserves the embedding. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.HarmonicGraph

variable {E F L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup L] [NormedSpace ℝ L]
  (U : Opens E) (g : E → F) (T : (E × F) ≃L[ℝ] L)

def conjugate (hg : ContDiffOn ℝ ∞ g U) : OpenPartialHomeomorph L L :=
  (T.symm.toHomeomorph.toOpenPartialHomeomorph.trans (shear U g hg)).transHomeomorph T.toHomeomorph

theorem conjugate_chart (hg : ContDiffOn ℝ ∞ g U) :
    conjugate U g T hg ∈ IsManifold.maximalAtlas 𝓘(ℝ,L) ∞ L := by
  let A := T.symm.toHomeomorph.toOpenPartialHomeomorph.trans (shear U g hg)
  have h : ContDiffOn ℝ ∞ (g ∘ Prod.fst : E × F → F) (Prod.fst ⁻¹' U) :=
    hg.comp contDiff_fst.contDiffOn (fun _ h ↦ h)
  have ha : ContMDiffOn 𝓘(ℝ,L) 𝓘(ℝ,E × F) ∞ A A.source := by
    exact contMDiffOn_iff_contDiffOn.mpr
      ((contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub h)).comp
        T.symm.contDiff.contDiffOn (fun _ hz ↦ hz.2))
  have hi : ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,L) ∞ A.symm A.target := by
    exact contMDiffOn_iff_contDiffOn.mpr (T.contDiff.comp_contDiffOn
      ((contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add h)).mono (fun _ hz ↦ hz.1)))
  obtain ⟨h₁,h₂⟩ := SmoothSlices.linear_chart ha hi T
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ h₁ h₂

theorem coordinates_embedding (hg : ContDiffOn ℝ ∞ g U) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,L) ∞ (T ∘ graph U g) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F:=F) ?_,
    T.toHomeomorph.isEmbedding.comp (embedding U g hg)⟩
  intro x
  have h (y : U) : (T ∘ graph U g) y ∈ (conjugate U g T hg).source := by
    change T (graph U g y) ∈ univ ∩ T.symm ⁻¹' (shear U g hg).source
    refine ⟨mem_univ _,?_⟩
    rw [mem_preimage,T.symm_apply_apply]
    exact y.property
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts T (chartAt E x) (conjugate U g T hg)
    (mem_chart_source E x) (h x) (IsManifold.chart_mem_maximalAtlas x)
    (conjugate_chart U g T hg) (fun y _ ↦ h y) ?_
  intro v hv
  have ht : v ∈ (chartAt E x).target := by simpa only [mfld_simps] using hv
  let y := (chartAt E x).symm v
  have hy : y.val=v := (chartAt E x).right_inv ht
  change T (shear U g hg (T.symm (T (graph U g y))))=T (v,0)
  rw [T.symm_apply_apply]
  change T (y.val,g y.val-g y.val)=T (v,0)
  rw [hy,sub_self]

end ANNS.HarmonicGraph
