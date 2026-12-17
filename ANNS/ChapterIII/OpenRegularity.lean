module

public import ANNS.ChapterIII.LiftImmersion

/-! # ANNS III.2.11. Holomorphicity on an open source and holomorphic representatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {U : Opens X} {p : U} {s : U → Y}

theorem regular_open (he : ∀ u : U, F u = s u) :
    (A.openAtlas U).RegularAt B s p ↔ A.RegularAt B F p.val := by
  constructor
  · intro hs
    let h := U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hv := Lift.inverse A h p h.apply_self_mem_localInverseAt_source
    have ht : (A.openAtlas U).RegularAt B s (h.localInverseAt p p.val) := by
      rw [h.localInverseAt_apply_self]
      exact hs
    apply (ht.comp hv).congr
    filter_upwards [(h.localInverseAt p).open_source.eventually_mem
      h.apply_self_mem_localInverseAt_source] with z hz
    exact (he _).symm.trans (congrArg F (h.apply_localInverseAt_of_mem hz))
  · intro hf
    exact (hf.comp (F := Subtype.val) (x := p) ((A.open_embedding U).immersion.regular p)).congr
      (Eventually.of_forall he)

theorem good_open {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {v : U → D} {w : X → D} (he : ∀ u : U, w u = v u) :
    (A.openAtlas U).Good v p ↔ A.Good w p.val := by
  constructor
  · intro hv
    let h := U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hu := Lift.inverse A h p h.apply_self_mem_localInverseAt_source
    have ht : (A.openAtlas U).Good v (h.localInverseAt p p.val) := by
      rw [h.localInverseAt_apply_self]
      exact hv
    apply (ht.comp hu).congr
    filter_upwards [(h.localInverseAt p).open_source.eventually_mem
      h.apply_self_mem_localInverseAt_source] with z hz
    exact (he _).symm.trans (congrArg w (h.apply_localInverseAt_of_mem hz))
  · intro hw
    exact (hw.comp (F := Subtype.val) (x := p) ((A.open_embedding U).immersion.regular p)).congr
      (Eventually.of_forall he)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
