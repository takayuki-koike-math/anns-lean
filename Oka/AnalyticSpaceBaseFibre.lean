module

public import Oka.AnalyticSpacePointIdeal
public import Oka.AnalyticSpaceImmersionCompare
public import Oka.SquareFibreTensor

/-! The closed-fibre comparison is an isomorphism by pasting two pullbacks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

open Cartan
variable (p : Z)

include sq in
theorem section_pullback :
    IsPullback ((closedFibre g p).inclusion ≫ j) ((pt_closed (pointIn p)).map g)
      f (pointIn (X := Y) (k.base p)) := by
  have q := (fibre_isPullback g p).paste_horiz sq
  rw [show pointIn p ≫ k = pointIn (X := Y) (k.base p) from reduced_ext fun _ => rfl] at q
  exact q

theorem fibre_pulled (f : X ⟶ Y) (y : Y) (x : X) :
    IdealFamily.pulled f.lift (TraceFormal.pointIdeal Y.T y) x = (closedFibre f y).ideal x := by
  rw [← pointIdeal_eq]

theorem fibre_rings (z : Fiber g.base p) :
    Function.Bijective (BaseSquare.fibreRings f.lift g.lift k.lift (commutes sq.w) p z) := by
  let t := onFibre g p z.val z.property
  have l := section_pullback sq p
  have h := pt_closed (pointIn (X := Y) (k.base p))
  exact (h.stable l).quotient_bijective t
    ((fibre_pulled f (k.base p) (j.base z.val)).trans (h.kernel_pullback l t).symm)
    ((fibre_pulled g p z.val).trans ((closedFibre g p).kernel t).symm)
    (fun _ h' => BaseSquare.maps_pulled f.lift g.lift (commutes sq.w)
      (BaseSquare.maps_point k.lift p) z.val _ h')
end BaseChange
end Oka.Grauert.AnalyticSpace
