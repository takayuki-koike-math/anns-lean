module

public import ANNS.ChapterIII.ProjectivePointWeil

/-! # ANNS III.2.66. The transition of [p] is z on the overlap, matching the dual tautological bundle -/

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

namespace PointOnLine

open ANNS.Projective ProjectiveAtlas ProjectiveMetric ProjectiveMetric.Annuli
open LocalEquation Fractions Principal Along
open scoped LinearAlgebra.Projectivization nonZeroDivisors

set_option maxRecDepth 4096

open Descent LineDegree

theorem transition_z {T : Opens base.space} (i : T ≤ chart 1) (j : T ≤ chart 0) :
    (Cartier.Twist.Eqn.change at_finite at_infinity i j).val = cut i z := by
  have h := Cartier.Twist.Eqn.ratio at_finite at_infinity i j
  rw [map_one,div_one,lift_cut] at h
  exact incl_injective base T (congrArg Units.val h)

abbrev dualFrame (i : Fin 2) : Descent.Frame hyperplane.sheaf (chart i) :=
  hyperplane.data.frames.line.frame (pivot i)

theorem dual_value_z {T : Opens base.space} (i : T ≤ chart 1) (j : T ≤ chart 0) (x : T) :
    base.value x (Descent.Frame.trans (dualFrame 1) (dualFrame 0) i j).val =
      coord 1 x.val := by
  let c := hyperplane.data.frames.line
  have e := congrArg (fun w ↦ (unitSection base.space.toRingedSpace T w).toMul.val)
    (c.edge_a (pivot 1) (pivot 0) i j)
  have et : c.atlas.g (pivot 1) (pivot 0) i j =
      (Descent.Frame.trans (dualFrame 1) (dualFrame 0) i j).val := e
  rw [← et]
  refine (Atlas.value _ _).trans ?_
  exact (HolBundle.Line.cech_transition hyperplane (pivot 1) (pivot 0) i j x).trans
    (dual_change (i x.property) (j x.property))

theorem transition_eq {T : Opens base.space} (i : T ≤ chart 1) (j : T ≤ chart 0) :
    Cartier.Twist.Eqn.change at_finite at_infinity i j =
      Descent.Frame.trans (dualFrame 1) (dualFrame 0) i j := by
  apply Units.ext
  rw [transition_z]
  apply Subtype.ext
  funext x
  exact (dual_value_z i j x).symm.trans (Atlas.value _ _)

end PointOnLine

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
