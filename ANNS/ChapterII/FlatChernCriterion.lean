module

public import ANNS.ChapterII.FlatChernKernel

/-! # ANNS II.3.86–88. A topological line admits flat transition functions exactly when its complex Chern class vanishes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Transition ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    {ι : Type}


theorem flat_presentation_iff (P : Presentation X ℂˣ ℂ) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, P.atlas.Isomorphic F.space.atlas) ↔
      Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (chern P.atlas.cocycle) = 0 := by
  constructor
  · rintro ⟨F,hF⟩
    rw [(chern_eq_iff_isomorphic P F.space).mpr hF]
    exact flat_killed _ F.flat
  · intro h
    obtain ⟨J,c,hc,he⟩ := (flat_range (chern P.atlas.cocycle)).mpr h
    let F : CousinData.Flat.Presented X ℂˣ ℂ := ⟨(Datum.mk J c).bundle ℂ,hc⟩
    exact ⟨F,(chern_eq_iff_isomorphic P F.space).mp he.symm⟩

theorem flat_trivial_iff :
    (∀ F : CousinData.Flat.Presented X ℂˣ ℂ,
      F.space.atlas.Isomorphic (Transition.productAtlas X)) ↔
      Function.Injective (Sheaf.H.map.{0} (coefficient X (fromInteger ℂ 1)) 2) := by
  refine ⟨?_,flat_product_of_injective⟩
  intro h
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨J,c,hc,he⟩ := (flat_range x).mpr hx
  let F : CousinData.Flat.Presented X ℂˣ ℂ := ⟨(Datum.mk J c).bundle ℂ,hc⟩
  exact he.symm.trans ((chern_zero_iff_product F.space).mpr (h F))

end ANNS.ChapterII.ContinuousAtlas
