module

public import ANNS.ChapterII.FlatExtensionBundle
public import ANNS.ChapterI.MonoLines

/-! # Example II.3.117, p. 323. Complex, unitary and subgroup-valued flat extensions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical

open scoped ANNS.CousinData.Flat
variable [T3Space X] {Z : Set X} (hZ : IsCompact Z)
include hZ

theorem example_3_117_complex : ExtensionProperty Z ℂˣ ℂ := by
  apply extension_property hZ (1 : ℂ)
  intro a b e
  apply Units.ext
  change (a : ℂ) * 1 = (b : ℂ) * 1 at e
  simpa only [mul_one] using e

theorem example_3_117_unitary : ExtensionProperty Z Circle ℂ := by
  apply extension_property hZ (1 : ℂ)
  intro a b e
  apply Subtype.ext
  change (a : ℂ) * 1 = (b : ℂ) * 1 at e
  simpa only [mul_one] using e

theorem example_3_117 (G : Subgroup ℂˣ) : ExtensionProperty Z G ℂ := by
  apply extension_property hZ (1 : ℂ)
  intro a b e
  apply Subtype.ext
  apply Units.ext
  change (a.val : ℂ) * 1 = (b.val : ℂ) * 1 at e
  simpa only [mul_one] using e

end Extension
end FlatClass
end ANNS.ChapterII.Transition
