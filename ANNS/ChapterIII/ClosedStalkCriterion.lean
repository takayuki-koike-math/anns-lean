module

public import ANNS.ChapterIII.ClosedUniversal

/-! # A closed topological embedding surjective on stalks presents its closed subspace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1090000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

namespace ClosedCriterion
open TopCat.Presheaf

variable (i : T ⟶ R)

theorem lifts_at_image (b : Topology.IsClosedEmbedding i.val.base)
    (a : ∀ x, Function.Surjective (i.val.stalkMap x)) (x : T.space) :
    Function.Surjective ((stalkFunctor CommRingCat (i.val.base x)).map i.val.c) := by
  let f := T.space.presheaf.stalkPushforward CommRingCat i.val.base x
  have k : Function.Bijective f :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (stalkPushforward.stalkPushforward_iso_of_isInducing _ b.isInducing _ _)
  intro s
  obtain ⟨z,hz⟩ := a x (f s)
  exact ⟨z,k.1 hz⟩

theorem presentation (b : Topology.IsClosedEmbedding i.val.base)
    (a : ∀ x, Function.Surjective (i.val.stalkMap x)) :
    ClosedEmbedding.Presentation i := by
  refine ⟨b,?_⟩
  intro U s y hy
  by_cases k : y ∈ Set.range i.val.base
  · obtain ⟨x,rfl⟩ := k
    let G : R.space.toTopCat.Presheaf CommRingCat.{0} :=
      (pushforward CommRingCat i.val.base).obj T.space.presheaf
    obtain ⟨z,e⟩ := lifts_at_image i b a x (G.germ U _ hy s)
    obtain ⟨V,hv,v,rfl⟩ := R.space.presheaf.exists_germ_eq z
    rw [stalkFunctor_map_germ_apply] at e
    obtain ⟨W,hw,j,l,t⟩ := G.germ_eq _ hv hy _ _ e
    refine ⟨W,l.le,hw,R.space.presheaf.map j.op v,?_⟩
    exact (ConcreteCategory.congr_hom (i.val.c.naturality j.op) v).trans t
  · let D : Opens R.space := ⟨(Set.range i.val.base)ᶜ,b.isClosed_range.isOpen_compl⟩
    refine ⟨U ⊓ D,inf_le_left,⟨hy,k⟩,0,?_⟩
    apply TopCat.Presheaf.section_ext T.space.sheaf ((Opens.map i.val.base).obj (U ⊓ D))
    exact fun z hz ↦ (hz.2 ⟨z,rfl⟩).elim

end ClosedCriterion

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
