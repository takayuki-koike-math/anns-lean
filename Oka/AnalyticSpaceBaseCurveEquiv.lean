module

public import Oka.AnalyticSpaceBasePointEquiv
public import Oka.AnalyticSpaceBasePointSource
public import Oka.CurveParameterIdeal
public import Oka.CurveLocalRank

/-! Over a curve the target of point comparison is the stalk for the quotient by the parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable [SecondCountableTopology Y] {B : Functions Y}
variable (c : Curve.Coordinate B)
variable {W X : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ ofReduced c.atlas} {k : pt ⟶ ofReduced c.atlas}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R) (q : ℕ) (p : pt)
variable (h : ProperSupport f.base M) (m : M.IsFiniteType)
variable (r : Parameter.Regular f.lift M (c.parameter (k.base p)))

theorem curve_unit (P : SheafOfModules.{0} B.R) :
    (unitLinear k p P).ker = (Curve.mult c P (k.base p)).range := by
  rw [unit_point_ker]
  have a := LocalRank.filtration c P (k.base p) 1
  rw [pow_one] at a
  exact a

theorem curve_source (P : SheafOfModules.{0} B.R) :
    Module.finrank ℂ (G pt.scalars ((pull k).obj P) p) = Curve.size c P (k.base p) :=
  (residue_dimension k p P).trans (LocalRank.curve_size c P (k.base p))

abbrev restricted := (image f q).obj (Parameter.fibre f.lift M (c.parameter (k.base p)))

def curveEquiv (h : ProperSupport f.base M) (m : M.IsFiniteType) :
    G c.atlas.scalars (restricted c (f := f) (k := k) M q p) (k.base p) ≃ₗ[ℂ]
      G pt.scalars ((image g q).obj ((pull j).obj M)) p :=
  (FibreStalk.via c.atlas.scalars (k.base p)
    ((image f q).mapIso (Curve.coefficientIso c f.lift M X.scalars (k.base p) m))).symm.trans
      (pointEquiv sq M q p h)

theorem curve_formula (x : G c.atlas.scalars ((image f q).obj M) (k.base p)) :
    curveEquiv c sq M q p h m
      (Adic.pushMap f.lift q c.atlas.scalars (k.base p)
        (Parameter.proj f.lift M (c.parameter (k.base p))) x) =
      morph pt.scalars p (change sq q M) (unitLinear k p _ x) := by
  let i := Curve.coefficientIso c f.lift M X.scalars (k.base p) m
  let e := FibreStalk.via c.atlas.scalars (k.base p) ((image f q).mapIso i)
  have w : e (specializeAt (f := f) M q (k.base p) x) =
      Adic.pushMap f.lift q c.atlas.scalars (k.base p)
        (Parameter.proj f.lift M (c.parameter (k.base p))) x := by
    erw [← Curve.coefficient_comm c f.lift M X.scalars (k.base p) m]
    exact (Adic.push_comp f.lift q c.atlas.scalars (k.base p)
      (IdealFamily.toClosed f.lift X.scalars {k.base p} M) i.hom x).symm
  rw [← w]
  exact (congrArg (pointEquiv sq M q p h)
    (e.symm_apply_apply (specializeAt (f := f) M q (k.base p) x))).trans (point_formula sq M q p h x)
end BaseChange
end Oka.Grauert.AnalyticSpace
