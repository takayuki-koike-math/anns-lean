module

public import ANNS.ChapterIII.TangentCoordinateFrames
public import ANNS.ChapterIII.DualTransition
public import ANNS.ChapterIII.DeterminantBundle
public import ANNS.ChapterIII.LinePicard

/-! # ANNS p.409. The canonical bundle and the Jacobian cocycle of coordinate changes. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace Tangent

variable {A : Atlas X} (h : A.Pure n)

open HolBundle.Presentation

abbrev canonical : Object A 1 := Exterior.determinant (cotangent h).data

theorem velocity_matrix (p q : X) {x : X} (hp : x ∈ (h.coord p).source)
    (hq : x ∈ (h.coord q).source) :
    ((bundle h).data.transition q p x).val =
      Jacobian.hol ((h.coord p).symm.trans (h.coord q)) (h.coord p x) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  exact (coordinate h p q hp hq _).trans (h.velocity_matrix p q x _).symm

theorem cotangent_change (p q : X) {x : X} (hp : x ∈ (h.coord p).source)
    (hq : x ∈ (h.coord q).source) :
    ((cotangent h).data.transition p q x).val =
      (Jacobian.hol ((h.coord p).symm.trans (h.coord q)) (h.coord p x))ᵀ :=
  (Dual.transpose (bundle h).data (i := p) (j := q) hp hq).trans
    (congrArg Matrix.transpose (velocity_matrix h p q hp hq))

theorem canonical_transition (p q : X) {x : X} (hp : x ∈ (h.coord p).source)
    (hq : x ∈ (h.coord q).source) :
    ((canonical h).data.transition p q x).val 0 0 =
      (Jacobian.hol ((h.coord p).symm.trans (h.coord q)) (h.coord p x)).det :=
  (Exterior.determinant_transition (cotangent h).data (i := p) (j := q) hp hq).trans
    ((Dual.det (bundle h).data (i := p) (j := q) hp hq).trans
      (congrArg Matrix.det (velocity_matrix h p q hp hq)))

theorem canonical_cech (p q : X) {U : Opens X} (hp : U ≤ window h p)
    (hq : U ≤ window h q) (y : U) :
    GeometricDescent.atPoint A.functions y ((canonical h).data.frames.line.atlas.g p q hp hq) =
      (Jacobian.hol ((h.coord p).symm.trans (h.coord q)) (h.coord p y.val)).det :=
  (Line.cech_transition (canonical h) p q hp hq y).trans
    (canonical_transition h p q (hp y.property) (hq y.property))

end Tangent

end ANNS.ChapterIII.ComplexGeometry
