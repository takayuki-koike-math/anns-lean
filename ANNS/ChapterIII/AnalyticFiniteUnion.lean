module

public import ANNS.ChapterIII.UpperLocalDimension
public import ANNS.ChapterIII.AnalyticGermTest
public import ANNS.ChapterIII.GermOperations

/-! # ANNS III.2.52. Local finite unions and the dimension of each component -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Branches

variable {ι : Type}

theorem finite_union (h : IsComplexSpace R) (x : R.space) (E : ι → Set R.space)
    {I : Set ι} (hf : I.Finite) (ha : ∀ i, Analytic R x (setGerm R x (E i))) :
    Analytic R x (setGerm R x (⋃ i ∈ I, E i)) := by
  induction I, hf using Set.Finite.induction_on with
  | empty =>
    rw [Set.biUnion_empty]
    exact analytic_bot h x
  | @insert i I _ _ ih =>
    rw [Set.biUnion_insert,set_union]
    exact (ha i).sup ih

theorem germs_inter (h : IsComplexSpace R) (ha : Analytic R x (setGerm R x A))
    (hb : Analytic R x (setGerm R x B)) : Analytic R x (setGerm R x (A ∩ B)) :=
  Analytic.inf h ha hb

end Branches

namespace Dimension

open Components

theorem component_finite (h : IsComplexSpace R) (i : pieces R) :
    ∃ d : ℕ, componentDim R i = d := by
  obtain ⟨y,hy⟩ := (piece_properties h i).2.1.nonempty
  rw [dim_at_regular h hy]
  exact local_finite h y

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
