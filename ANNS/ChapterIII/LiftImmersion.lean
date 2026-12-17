module

public import ANNS.ChapterIII.ImmersionTests
public import ANNS.ChapterIII.LiftHolomorphic

/-! # ANNS III.2.9. Local biholomorphisms and open restrictions -/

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

open Function Topology

variable {a : Chart X} {b : Chart Y}

theorem Lift.immersion (B : Atlas Y) (h : IsLocalHomeomorph F) :
    (atlas B h).Immersion B F := by
  intro x
  apply (left_inverse_iff (projection B h x)).mpr
  refine ⟨h.localInverseAt x,inverse B h x h.apply_self_mem_localInverseAt_source,?_⟩
  filter_upwards [(h.localInverseAt x).open_target.mem_nhds h.self_mem_localInverseAt_target]
    with z hz
  exact (congrArg (h.localInverseAt x) (congrFun (h.localInverseAt_symm x) z).symm).trans
    ((h.localInverseAt x).right_inv hz)

def openAtlas (A : Atlas X) (U : Opens X) : Atlas U :=
  Lift.atlas A U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

theorem open_embedding (A : Atlas X) (U : Opens X) :
    (A.openAtlas U).Embedding A Subtype.val :=
  ⟨Lift.immersion A U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph,.subtypeVal⟩

theorem open_pure (ha : A.Pure n) (U : Opens X) : (A.openAtlas U).Pure n := fun x ↦ ha x.val

theorem to_open_iff (U : Opens Y) (f : X → U) :
    A.RegularAt (B.openAtlas U) f x ↔ A.RegularAt B (Subtype.val ∘ f) x := by
  refine ⟨fun hf ↦ ((B.open_embedding U).immersion.regular _).comp hf,fun hf ↦ ?_⟩
  exact Lift.lift B U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (IsEmbedding.subtypeVal.continuousAt_iff.mpr hf.1) hf

end Atlas

end ANNS.ChapterIII.ComplexGeometry
