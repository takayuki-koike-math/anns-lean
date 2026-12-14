module

public import ANNS.ChapterI.SmoothSliceEmbedding

/-! # I.8.66. Closed graphs of smooth functions on open sets give proper smooth embeddings. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.HarmonicGraph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (U : Opens E) (g : E → F)

def graph (x : U) : E × F := (x.val,g x.val)

def shear (hg : ContDiffOn ℝ ∞ g U) : OpenPartialHomeomorph (E × F) (E × F) where
  toFun z := (z.1,z.2-g z.1)
  invFun z := (z.1,z.2+g z.1)
  source := Prod.fst ⁻¹' U
  target := Prod.fst ⁻¹' U
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv' _ _ := Prod.ext rfl (add_sub_cancel_right _ _)
  open_source := U.isOpen.preimage continuous_fst
  open_target := U.isOpen.preimage continuous_fst
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.sub (hg.continuousOn.comp continuous_fst.continuousOn
      (fun _ h ↦ h)))
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.add (hg.continuousOn.comp continuous_fst.continuousOn
      (fun _ h ↦ h)))

theorem shear_chart (hg : ContDiffOn ℝ ∞ g U) :
    shear U g hg ∈ IsManifold.maximalAtlas 𝓘(ℝ,E × F) ∞ (E × F) := by
  have h : ContDiffOn ℝ ∞ (g ∘ Prod.fst : E × F → F) (Prod.fst ⁻¹' U) :=
    hg.comp contDiff_fst.contDiffOn (fun _ h ↦ h)
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact contMDiffOn_iff_contDiffOn.mpr (contDiff_fst.contDiffOn.prodMk
      (contDiff_snd.contDiffOn.sub h))
  · exact contMDiffOn_iff_contDiffOn.mpr (contDiff_fst.contDiffOn.prodMk
      (contDiff_snd.contDiffOn.add h))

theorem embedding (hg : ContDiffOn ℝ ∞ g U) : IsEmbedding (graph U g) :=
  IsEmbedding.of_comp (continuous_subtypeVal.prodMk hg.continuousOn.domRestrict)
    continuous_fst IsEmbedding.subtypeVal

theorem smoothEmbedding (hg : ContDiffOn ℝ ∞ g U) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,E × F) ∞ (graph U g) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F:=F) ?_,embedding U g hg⟩
  intro x
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.refl ℝ (E × F)) (chartAt E x) (shear U g hg)
    (mem_chart_source E x) x.property (IsManifold.chart_mem_maximalAtlas x)
    (shear_chart U g hg) (fun y _ ↦ y.property) ?_
  intro v hv
  have ht : v ∈ (chartAt E x).target := by simpa only [mfld_simps] using hv
  let y := (chartAt E x).symm v
  have hy : y.val=v := (chartAt E x).right_inv ht
  change (y.val,g y.val-g y.val)=(v,0)
  rw [hy,sub_self]

theorem proper (hg : ContDiffOn ℝ ∞ g U) (hc : IsClosed (range (graph U g))) :
    IsProperMap (graph U g) :=
  (IsClosedEmbedding.mk (embedding U g hg) hc).isProperMap

end ANNS.HarmonicGraph
