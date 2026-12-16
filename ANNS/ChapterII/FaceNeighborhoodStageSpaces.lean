module

public import ANNS.ChapterII.FaceNeighborhoodUses
public import ANNS.ChapterII.CechSectionDimensions

/-! # ANNS II.3.118. The intersection structures and separated finite quotients for the whole tower. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood.Tower

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)
open Comparison.Trace
attribute [local instance] OrderedCech.has_ext
variable {F : AbSheaf X}
open FrechetCech FrechetCech.Sequence
variable (D : Tower Z) (hr : Rigid F) (a : Scalars F) (hf : a.FiniteOnContractibles)
    (q : ℕ)


include hf

theorem frechet_stages (m : ℕ) :
    letI := a.spaces
    FrechetIntersections F (D.stages T hr m).family :=
  a.frechet hf (D.P m).good

theorem separated_stages (m : ℕ) :
    letI := a.spaces
    T2Space (term (D.stages T hr) q m) := by
  have := (D.P m).finite
  exact a.hausdorff hf (D.P m).good q

theorem finite_stages (m : ℕ) :
    letI := a.spaces
    FiniteDimensional ℂ (term (D.stages T hr) q m) := by
  have := (D.P m).finite
  exact a.quotient_finite hf (D.P m).good q

end ANNS.ChapterII.FaceNeighborhood.Tower
