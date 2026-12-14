module

public import ANNS.ChapterI.SubmersionPlaques
public import ANNS.ChapterI.SmoothSliceMaximalAtlas

/-! # I.8.67. The tangential coordinates on every connected plaque form a leaf chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N}

theorem Projection.plaque_chart {p : M} (P : Projection E F f p)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ x,Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) {x : M} (hx : x ∈ P.box.source)
    [ChartedSpace (FiberModel E F) ↥(leaf f x)] [IsManifold 𝓘(ℝ,FiberModel E F) ∞ ↥(leaf f x)]
    (h : Manifold.IsSmoothEmbedding 𝓘(ℝ,FiberModel E F) 𝓘(ℝ,E) ∞
      (Subtype.val : ↥(leaf f x) → M)) :
    ∃ e : OpenPartialHomeomorph ↥(leaf f x) (FiberModel E F),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ,FiberModel E F) ∞ ↥(leaf f x) ∧
      e.source=Subtype.val ⁻¹' P.plaque x ∧ ∀ z ∈ e.source,e z=(P.box z.val).2 := by
  let A : Atlas E F (FiberModel E F) (leaf f x) :=
    (regularAtlas hf (f x) (fun z _ ↦ hr z)).component x (show x ∈ f ⁻¹' {f x} from rfl)
  obtain ⟨W,wo,wx,ws,hw,hl⟩ := P.plaque_window hf hr hx
  let t : F × FiberModel E F := ((P.box x).1,0)
  let B := (P.box.restr W).transHomeomorph (Homeomorph.subRight t)
  have bs : B.source=W := by
    change (P.box.restr W).source=W
    rw [OpenPartialHomeomorph.restr_source' _ _ wo,inter_eq_self_of_subset_right ws]
  have hb : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × FiberModel E F) ∞ B B.source :=
    (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
      (P.smooth.mono (bs.subset.trans ws))
  have hi : ContMDiffOn 𝓘(ℝ,F × FiberModel E F) 𝓘(ℝ,E) ∞ B.symm B.target :=
    P.inverse.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn (fun _ h ↦ h.1)
  have he (z : M) (hz : z ∈ B.source) : z ∈ leaf f x ↔ (B z).1=0 := by
    have hzW := bs.subset hz
    change _ ↔ (P.box z).1-(P.box x).1=0
    rw [sub_eq_zero,← P.level_iff hx (ws hzW)]
    exact ⟨leaf_constant f x,fun h' ↦ (hl.subset (hw.symm.subset ⟨hzW,h'⟩)).2⟩
  obtain ⟨e,hem,hes,heq⟩ := A.adapted_chart h ⟨x,mem_leaf f x⟩ B (bs.symm.subset wx) he hb hi
  refine ⟨e,hem,?_,fun z _ ↦ ?_⟩
  · rw [hes,bs,hl]
    ext z
    exact (and_iff_left z.property).symm
  · rw [heq]
    exact sub_zero _

end ANNS.SmoothSlices
