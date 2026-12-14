module

public import ANNS.ChapterI.SmoothSliceEmbedding

/-! # The smooth structure on a slice does not depend on the chosen flattenings -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

variable {E M F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {S : Set M}

namespace Atlas

theorem in_maximalAtlas (A : Atlas E F K S) [ChartedSpace K S] [IsManifold 𝓘(ℝ,K) ∞ S]
    (h : Manifold.IsSmoothEmbedding 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (Subtype.val : S → M)) (p : S) :
    A.chart p ∈ IsManifold.maximalAtlas 𝓘(ℝ,K) ∞ S := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact contDiff_snd.contMDiff.comp_contMDiffOn
      ((A.smooth p).comp h.contMDiff.contMDiffOn (fun _ hz ↦ hz))
  · intro v hv
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.iff_comp_isImmersionAt (h.isImmersion.isImmersionAt _)).mpr
    refine ⟨(A.chart p).continuousAt_symm hv,?_⟩
    have hc : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (Subtype.val ∘ (A.chart p).symm) (A.chart p).target :=
      ((A.inverse p).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        (show MapsTo (fun w : K ↦ ((0 : F),w)) (A.chart p).target (A.box p).target
          from fun _ h ↦ h)).congr fun _ hz ↦ A.param_val p hz
    exact hc.contMDiffAt ((A.chart p).open_target.mem_nhds hv)

theorem adapted_chart (A : Atlas E F K S) [ChartedSpace K S] [IsManifold 𝓘(ℝ,K) ∞ S]
    (h : Manifold.IsSmoothEmbedding 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (Subtype.val : S → M)) (p : S)
    (B : OpenPartialHomeomorph M (F × K)) (hp : p.val ∈ B.source)
    (hs : ∀ z ∈ B.source, z ∈ S ↔ (B z).1=0)
    (hb : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × K) ∞ B B.source)
    (hi : ContMDiffOn 𝓘(ℝ,F × K) 𝓘(ℝ,E) ∞ B.symm B.target) :
    ∃ e : OpenPartialHomeomorph S K,e ∈ IsManifold.maximalAtlas 𝓘(ℝ,K) ∞ S ∧
      e.source=Subtype.val ⁻¹' B.source ∧ ∀ z : S,e z=(B z.val).2 := by
  classical
  let C : Atlas E F K S :=
    { box := fun x ↦ if x=p then B else A.box x
      mem := by
        intro x
        split
        · subst x;exact hp
        · exact A.mem x
      slice := by intro x;split;exact hs;exact A.slice x
      smooth := by intro x;split;exact hb;exact A.smooth x
      inverse := by intro x;split;exact hi;exact A.inverse x
      model := A.model }
  refine ⟨C.chart p,C.in_maximalAtlas h p,?_,?_⟩
  · change Subtype.val ⁻¹' (C.box p).source=_
    simp only [C,ite_true]
  · intro z
    change (C.box p z.val).2=_
    simp only [C,ite_true]

end Atlas

end ANNS.SmoothSlices
