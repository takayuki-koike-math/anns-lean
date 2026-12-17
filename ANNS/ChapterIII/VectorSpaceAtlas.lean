module

public import ANNS.ChapterIII.OpenRegularity
public import ANNS.ChapterIII.AtlasLinearMaps

/-! # ANNS III.2.14–15. A vector space with a chosen basis and the two open-set tests. -/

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

theorem into_open {s : X → Y} {U : Opens Y} {v : X → U}
    (he : ∀ z, s z = (v z).val) :
    A.RegularAt (B.openAtlas U) v x ↔ A.RegularAt B s x := by
  have e : s = Subtype.val ∘ v := funext he
  rw [e]
  exact ⟨fun h ↦ ((B.open_embedding U).immersion.regular _).comp h,
    fun h ↦ Lift.lift B U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (tendsto_subtype_rng.mpr h.1) h⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (e : E ≃L[ℂ] H n)

def via : Atlas E where
  chart _ := ⟨n,e.toHomeomorph.toOpenPartialHomeomorph⟩
  mem _ := mem_univ _
  transition _ _ _ hx _ := Chart.identity hx

theorem via_regular {s : X → E} :
    A.RegularAt (via e) s x ↔ A.Good s x := by
  rw [regularAt_iff ((via e).admits_chart (s x)) ((via e).mem _)]
  change (ContinuousAt s x ∧ ∀ j, A.Good (fun y ↦ e (s y) j) x) ↔ A.Good s x
  refine ⟨fun h ↦ ?_,fun h ↦ ⟨h.continuousAt,good_pi.mp (h.postcomp (e.analyticAt _))⟩⟩
  have he := (good_pi (D := fun y ↦ e (s y))).mpr h.2
  exact (he.postcomp (e.symm.analyticAt _)).congr
    (Eventually.of_forall fun y ↦ e.symm_apply_apply _)

theorem via_pure : (via e).Pure n := fun _ ↦ rfl

theorem via_good : ∀ p : E, (via e).Good id p :=
  fun p ↦ (via_regular e).mp (identity _ p)

theorem via_independent (d : E ≃L[ℂ] H m) : (via e).Equivalent (via d) :=
  ⟨fun p ↦ (via_regular d).mpr (via_good e p),fun p ↦ (via_regular e).mpr (via_good d p)⟩


end Atlas

end ANNS.ChapterIII.ComplexGeometry
