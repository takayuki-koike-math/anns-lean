module

public import Oka.AnalyticSpaceBaseClosedTrace
public import Oka.FibreStalkSupport

/-! The target of comparison over a reduced point identifies linearly with cohomology of the actual closed coefficients. The comparison acts by specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ Y} {k : pt ⟶ Y}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R)
variable (q : ℕ) (p : pt) (h : ProperSupport f.base M)

open IdealFamily

def pointEquiv (h : ProperSupport f.base M) :
    G Y.scalars ((image f q).obj (closedCoefficients f.lift X.scalars {k.base p} M))
        (k.base p) ≃ₗ[ℂ]
      G pt.scalars ((image g q).obj ((pull j).obj M)) p := by
  let _ := point_quotient g p ((pull j).obj M)
  exact (closedEquiv sq M q p h).trans (FibreStalk.via pt.scalars p
    ((image g q).mapIso (asIso (toClosed g.lift W.scalars {p} ((pull j).obj M))))).symm

abbrev specializeAt (x : Y) :=
  morph Y.scalars x ((image f q).map (toClosed f.lift X.scalars {x} M))

theorem stalk_comm (x : G Y.scalars ((image f q).obj M) (k.base p)) :
    closedLinear sq M q p (specializeAt (f := f) M q (k.base p) x) =
      specializeAt (f := g) ((pull j).obj M) q p
        (morph pt.scalars p (change sq q M) (unitLinear k p _ x)) := by
  let a := commutes sq.w
  let v := Ringed.unit j.lift.σ M
  have t := stalk_natural a v X.scalars W.scalars Y.scalars pt.scalars p q
    (toClosed f.lift X.scalars {k.base p} M)
    (toClosed g.lift W.scalars {p} ((pull j).obj M)) (fibreMap sq M p)
    (closed_comm f.lift g.lift k.lift a v X.scalars W.scalars p pt.atlas) x
  exact t.trans (congrArg (specializeAt (f := g) ((pull j).obj M) q p)
    (Ringed.adjoint_apply k.lift.σ Y.scalars pt.scalars p
      (derived a v X.scalars W.scalars q) x).symm)

theorem point_formula (x : G Y.scalars ((image f q).obj M) (k.base p)) :
    pointEquiv sq M q p h (specializeAt (f := f) M q (k.base p) x) =
      morph pt.scalars p (change sq q M) (unitLinear k p _ x) := by
  let _ := point_quotient g p ((pull j).obj M)
  let t := FibreStalk.via pt.scalars p
    ((image g q).mapIso (asIso (toClosed g.lift W.scalars {p} ((pull j).obj M))))
  exact (congrArg t.symm (stalk_comm sq M q p x)).trans (t.symm_apply_apply _)
end BaseChange
end Oka.Grauert.AnalyticSpace
