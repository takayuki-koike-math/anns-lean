module

public import ANNS.ChapterII.FaceNeighborhoodTower
public import ANNS.ChapterII.FaceNeighborhoodLines
public import ANNS.ChapterII.FaceNeighborhoodCells

/-! # ANNS II.3.117. Flat extension and simultaneous shrinking for a mathlib CW subcomplex. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars SimplicialStars.Cells Set Topology Filter Topology.RelCWComplex
open scoped Classical
variable {X : TopCat.{0}} [CWComplex (univ : Set X)]
    (T : Structure X) [T2Space X] (Z : Topology.CWComplex.Subcomplex (univ : Set X))
open Transition.FlatClass.Extension
open scoped ANNS.CousinData.Flat


include T in
theorem example_3_117_cells {W : Set X} (hw : W ∈ 𝓝ˢ (Z : Set X)) :
    ∃ N : Opens X, (N : Set X) ⊆ W ∧ Nonempty (StrongRetraction (Z : Set X) N) ∧
      UniqueOn (Z : Set X) N Circle ℂ ∧ UniqueOn (Z : Set X) N ℂˣ ℂ ∧
      ∀ G : Subgroup ℂˣ, UniqueOn (Z : Set X) N G ℂ :=
  example_3_117_cofinal T.triangulation (of_cells T Z) hw

include T in
theorem tower_cells (h : IsCompact (Z : Set X)) : Nonempty (WithRetracts (Z : Set X)) :=
  with_retracts T.triangulation h (of_cells T Z)

omit [T2Space X] in
theorem unique_stages (D : WithRetracts (Z : Set X)) (n : ℕ) (G : Subgroup ℂˣ) :
    UniqueOn (Z : Set X) (D.V n) G ℂ := by
  apply unique_of_retraction (D.retract n) (1 : ℂ)
  intro a b e
  apply Subtype.ext
  apply Units.ext
  change (a.val : ℂ) * 1 = (b.val : ℂ) * 1 at e
  simpa only [mul_one] using e

end ANNS.ChapterII.FaceNeighborhood
