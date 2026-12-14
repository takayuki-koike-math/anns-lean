module

public import ANNS.ChapterI.GreeneComplement
public import ANNS.ChapterI.GreeneProjection

/-! # From first-jet separation to mathlib smooth embeddings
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

namespace ANNS.GreeneWu
open Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem immersion_at (f : M → F) (a : M)
    (hs : ContDiffOn ℝ ∞ (f ∘ (chartAt E a).symm) (chartAt E a).target) {x : M}
    (hx : x ∈ (chartAt E a).source)
    (hi : Injective (fderiv ℝ (f ∘ (chartAt E a).symm) (chartAt E a x))) :
    Manifold.IsImmersionAtOfComplement (Extra E F) 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := by
  let c := chartAt E a
  obtain ⟨e,he,heq,h₁,h₂⟩ := normal_coordinates c.open_target hs (c.map_source hx) hi
  let T : (E × Extra E F) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
    have h := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ (f ∘ c.symm) (c x)).toLinearMap) hi
    simp only [finrank_prod,Extra,finrank_pi,Fintype.card_fin]
    omega)
  let b := e.symm.transHomeomorph T.toHomeomorph
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ,F) ∞ F :=
    b.mem_maximalAtlas_of_contMDiffOn
      (T.contDiff.comp_contDiffOn h₂).contMDiffOn
      (h₁.comp T.symm.contDiff.contDiffOn (fun _ h ↦ h)).contMDiffOn
  let O := {y | (c y,(0 : Extra E F)) ∈ e.source}
  let d := c.restr O
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M :=
    d.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_chart.mono (fun _ hz ↦ hz.1))
      (contMDiffOn_chart_symm.mono (fun _ hz ↦ hz.1))
  have H (y : M) (hy : y ∈ d.source) :
      f y ∈ b.source ∧ b (f y) = T (d y,0) := by
    have hf : e (c y,0) = f y := (heq _).trans (congrArg f (c.left_inv hy.1))
    rw [← hf]
    exact ⟨e.map_source (show y ∈ O from interior_subset hy.2),congrArg T (e.left_inv (show y ∈ O from interior_subset hy.2))⟩
  have hdx : x ∈ d.source := ⟨hx,mem_interior_iff_mem_nhds.mpr
    ((c.continuousAt hx).prodMk (continuousAt_const (y := (0 : Extra E F))) |>.preimage_mem_nhds (e.open_source.mem_nhds he))⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts T d b hdx (H x hdx).1 hd hb
    (fun y hy ↦ (H y hy).1) ?_
  intro z hz
  have hzt : z ∈ d.target := by simpa only [mfld_simps] using hz
  change b (f (d.symm z)) = T (z,0)
  rw [(H _ (d.map_target hzt)).2,d.right_inv hzt]

end ANNS.GreeneWu
