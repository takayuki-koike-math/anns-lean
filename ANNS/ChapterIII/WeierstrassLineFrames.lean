module

public import ANNS.ChapterIII.WeierstrassCartierCube

/-! # ANNS v1.2 p.516. Comparison of frames on the two charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

open Descent
open scoped Matrix

theorem write_coordinate (i : Fin 3) {x : Torus L} (hx : x ∈ patchAt L i) :
    (hyperplane L).data.write (QuotientLine.display (n := 2) i) x (Pi.single 0 1) =
      evalLine L (Pi.single i 1) x := by
  refine (((dualLine 2).data.baseCoordinates (param_regular L)).write_eq
    (i := QuotientLine.display i) (x := x) hx (Pi.single 0 1)).trans ?_
  exact (((dualLine 2).data.localFrame (pivot i)).column hx.2 0).trans
    (class_frame (p := parametrization L x) (i:=i) hx.1).symm

theorem hyperplane_change (i j : Fin 3) {x : Torus L}
    (hi : x ∈ patchAt L i) (hj : x ∈ patchAt L j) :
    ((hyperplane L).data.transition (QuotientLine.display (n:=2) i)
      (QuotientLine.display (n:=2) j) x).val 0 0 = entry L i j x := by
  have h := (hyperplane L).data.transition_apply (i := QuotientLine.display i)
    (j := QuotientLine.display j) (x:=x) hi hj (Pi.single 0 1)
  rw [write_coordinate L j hj] at h
  refine Eq.trans ?_ (read_basis L i j hi)
  simpa [Matrix.mulVec] using congrFun h 0

abbrev hyperplaneFrame (i : Fin 2) :
    Descent.Frame (hyperplane L).sheaf (patches L i) :=
  (hyperplane L).data.frames.line.frame (QuotientLine.display (side i))

variable {T : Opens (Torus L)} (a : T ≤ patches L 1) (b : T ≤ patches L 0)

theorem transition_value (y : T) :
    (surface L).value y
        (Descent.Frame.trans (hyperplaneFrame L 1) (hyperplaneFrame L 0) a b).val =
      entry L 2 0 y.val := by
  let c := (hyperplane L).data.frames.line
  let u := QuotientLine.display (n:=2) 2
  let v := QuotientLine.display (n:=2) 0
  have e := congrArg (fun w ↦ (unitSection (surface L).space.toRingedSpace T w).toMul.val)
    (c.edge_a u v a b)
  have et : c.atlas.g u v a b =
      (Descent.Frame.trans (hyperplaneFrame L 1) (hyperplaneFrame L 0) a b).val := e
  rw [← et]
  exact (Atlas.value _ _).trans ((HolBundle.Line.cech_transition (hyperplane L) u v a b y).trans
    (hyperplane_change L 2 0 (a y.property) (b y.property)))

theorem transition_first :
    (Cartier.Twist.Eqn.change (defines_near L) (defines_away L) a b).val =
      cut (R:=surface L) a (firstEntry L) := by
  have h := Cartier.Twist.Eqn.ratio (defines_near L) (defines_away L) a b
  rw [map_one,div_one,lift_cut] at h
  exact incl_injective (surface L) T (congrArg Units.val h)

theorem transition_equal :
    Cartier.Twist.Eqn.change (defines_near L) (defines_away L) a b =
      Descent.Frame.trans (hyperplaneFrame L 1) (hyperplaneFrame L 0) a b := by
  apply Units.ext
  rw [transition_first]
  apply Subtype.ext
  funext y
  exact (transition_value L a b y).symm.trans (Atlas.value _ _)

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
