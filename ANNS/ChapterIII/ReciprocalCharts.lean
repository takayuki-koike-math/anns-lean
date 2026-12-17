module

public import ANNS.ChapterIII.PivotAxis
public import ANNS.ChapterIII.CurveNormEvaluation

/-! # ANNS III.2.23. The projective line has reciprocal coordinates on the two pivot domains -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

abbrev patch (i : Fin 2) := localMap (pivot (n := 1) i)

abbrev recip (z : H 1) : H 1 := fun _ ↦ (z 0)⁻¹

theorem other_index (i j : Fin 2) (hne : i ≠ j) : i.succAbove 0 = j := by
  revert i j
  decide

theorem other_entry (i j : Fin 2) (hne : i ≠ j) (z : H 1) :
    normalizedVec i z j = z 0 := by
  rw [← other_index i j hne]
  exact vector_away _ _ _

theorem other_source (i j : Fin 2) (hne : i ≠ j) (z : H 1) :
    (patch i).symm z ∈ (patch j).source ↔ z 0 ≠ 0 := by
  rw [← other_entry i j hne z]
  exact mem_chartDomain_mk _ _ _

theorem reciprocal (i j : Fin 2) (hne : i ≠ j) : patch j ∘ (patch i).symm = recip := by
  funext z k
  rw [Subsingleton.elim k 0]
  change ratios (pivot j) (point (pivot i) z) 0 = (z 0)⁻¹
  rw [point,ratios_pivot,other_index j i hne.symm]
  change normalizedVec i z i / normalizedVec i z j = _
  rw [vector_at,other_entry i j hne,one_div]

theorem overlap_ne {i j : Fin 2} (hne : i ≠ j) {x : Space 1}
    (hi : x ∈ (patch i).source) (hj : x ∈ (patch j).source) : patch i x 0 ≠ 0 :=
  (other_source i j hne _).mp (by rwa [(patch i).left_inv hi])

theorem overlap_coord {i j : Fin 2} (hne : i ≠ j) {x : Space 1}
    (hi : x ∈ (patch i).source) : patch j x 0 = (patch i x 0)⁻¹ := by
  have e := congrFun (congrFun (reciprocal i j hne) (patch i x)) 0
  rw [Function.comp_apply,(patch i).left_inv hi] at e
  exact e

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
