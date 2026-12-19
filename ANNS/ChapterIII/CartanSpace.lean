module

public import ANNS.ChapterIII.SteinSpaceCriterion
public import ANNS.ChapterIII.SteinSupremum
public import ANNS.ChapterIII.CartanCohomology

/-! # ANNS III.2.165. Oka–Cartan A and B on Stein spaces, including nonreduced spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 585000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}

/-- A uniform finite tuple on an open neighbourhood of the given compact set. -/
theorem cartan_compact (h : IsComplexSpace R) (a : SteinSpace R) (l : Coherent M) :
    Cartan.CompactGeneration M := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  exact Cartan.compact_generation (ThickModel.thickening h) (a.oka h) l

/-- Both conclusions are on R with its original structure sheaf. -/
theorem cartan (h : IsComplexSpace R) (a : SteinSpace R) (l : Coherent M) :
    Cartan.GlobalGeneration M ∧ Cartan.PositiveVanishing M := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  exact Cartan.ab (ThickModel.thickening h) (a.oka h) l

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

