module

public import ANNS.ChapterII.FaceNeighborhoodTowerCenter
public import ANNS.ChapterII.CechLimitCocycles

/-! # ANNS II.3.118. Choose representatives for a bounded family on one finite good cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
variable [Trace.PointSeparated Z] (hZ : IsCompact Z)

theorem bounded (hf : a.FiniteOnContractibles)
    (A : Set (D.cohomology T hr a q hZ)) :
    letI := a.spaces
    Bornology.IsVonNBounded ℂ A ↔
    ∃ (i : ℕ) (B : Set (Zc F (D.P i).U q)), Bornology.IsVonNBounded ℂ B ∧
      (centerIn (D.stages T hr) (D.smaller T hr) q hZ (D.cover_cofinal T hr) i ∘
        (Bc F (D.P i).U q).mkQ) '' B = A := by
  let := a.spaces
  exact bounded_cocycles _ (D.smaller T hr) q (D.frechet_stages T hr a hf)
    (D.separated_stages T hr a hf q) (D.finite_stages T hr a hf q)
    hZ (D.cover_cofinal T hr) A

end ANNS.ChapterII.FaceNeighborhood.Tower
