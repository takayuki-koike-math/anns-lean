module

public import ANNS.ChapterII.FlatChernNatural
public import ANNS.ChapterII.SingularEdgeSpaces
public import ANNS.ChapterIII.ManifoldMaps
public import Mathlib.Analysis.Convex.Contractible

/-! # ANNS III.2.25. Vanishing of the integral Chern class gives *unrefined* continuous frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 340000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

variable (c : Cocycle ι X ℂˣ)

/-- Coordinate functions of all old frames in one common trivialization. -/
structure Splitting (c : Cocycle ι X ℂˣ) where
  value : ι → X → ℂˣ
  cont : ∀ i, ContinuousOn (value i) (c.U i)
  relation : ∀ i j x, x ∈ c.U i → x ∈ c.U j →
    value i x * c.transition i j x = value j x

variable [T2Space X] [ParacompactSpace X]

theorem vertex_of_zero {U : ι → Opens X} (hu : iSup U = ⊤) (a : A (units X) U 1)
    (ha : d (units X) U 1 a = 0) (he : firstChern hu a ha = 0) :
    ∃ b : A (units X) U 0, d (units X) U 0 b = a := by
  apply (cl_zero_iff a ha).mp
  apply exercise_II_3_ii (units X) hu
  apply (example_3_86 X).injective
  rw [map_zero,map_zero]
  exact he

theorem split_of_zero (h : chern (X := X) c = 0) : Nonempty (Splitting (X := X) c) := by
  obtain ⟨t,ht⟩ := vertex_of_zero (total (X := X) c) (edges (X := X) c)
    (ContinuousAtlas.closed (X := X) c) h
  refine ⟨⟨vertex t,fun i ↦ extend_continuous (point _ _ t i le_rfl),?_⟩⟩
  intro i j x hi hj
  have hx : x ∈ meet (opens (X := X) c) ![i,j] := by
    intro k
    fin_cases k
    · exact hi
    · exact hj
  have hd := vertex_delta t ![i,j] ⟨x,hx⟩
  rw [ht] at hd
  change c.transition i j x = vertex t j x / vertex t i x at hd
  rw [mul_comm,hd,div_mul_cancel]

theorem split_contractible [ContractibleSpace X] (hl : LocallyContractibleSpace X) :
    Nonempty (Splitting (X := X) c) := by
  have := SingularEdge.contractible_positive hl ℤ (by decide : 2 ≠ 0)
  exact split_of_zero c (Subsingleton.elim _ _)

theorem split_plane (a : Cocycle ι ℂ ℂˣ) :
    Nonempty (Splitting (X := TopCat.of ℂ) a) :=
  by
    let : StronglyLocallyContractibleSpace ℂ :=
      StronglyLocallyContractibleSpace.of_bases
        (p := fun _ r ↦ 0 < r) (s := fun x r ↦ Metric.ball x r)
        (fun _ ↦ Metric.nhds_basis_ball) fun x r hr ↦
          (convex_ball x r).contractibleSpace ⟨x,Metric.mem_ball_self hr⟩
    exact split_contractible (X := TopCat.of ℂ) a
      (StronglyLocallyContractibleSpace.locallyContractible (X := ℂ))

end LineDegree

end ANNS.ChapterIII.ComplexGeometry
