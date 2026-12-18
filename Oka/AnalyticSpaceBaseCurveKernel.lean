module

public import Oka.AnalyticSpaceBaseCurveEquiv
public import Oka.CurveParameterSurjective

/-! Regularity of one parameter makes the actual comparison injective on the stalk of every point pullback. -/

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

abbrev curveRes := Adic.pushMap f.lift q c.atlas.scalars (k.base p)
  (Parameter.proj f.lift M (c.parameter (k.base p)))

abbrev curveMap := morph pt.scalars p (change sq q M)

theorem curve_res_kernel (r : Parameter.Regular f.lift M (c.parameter (k.base p)))
    (x : G c.atlas.scalars ((image f q).obj M) (k.base p)) :
    curveRes c (f := f) (k := k) M q p x = 0 ↔
      unitLinear k p ((image f q).obj M) x = 0 := by
  refine (principal_kernel f.lift M q c.atlas.scalars (k.base p) r x).trans ?_
  exact (show x ∈ (Curve.mult c ((image f q).obj M) (k.base p)).range ↔
      unitLinear k p ((image f q).obj M) x = 0 from by
    rw [← curve_unit c (k := k) p,LinearMap.mem_ker]
    exact Iff.rfl)

theorem curve_inverse (x : G c.atlas.scalars ((image f q).obj M) (k.base p)) :
    (curveEquiv c sq M q p h m).symm
      (curveMap c sq M q p (unitLinear k p ((image f q).obj M) x)) =
    curveRes c (f := f) (k := k) M q p x :=
  (curveEquiv c sq M q p h m).symm_apply_eq.mpr (curve_formula c sq M q p h m x).symm

include h m r in
theorem curve_injective : Function.Injective (curveMap c sq M q p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := unit_onto k p ((image f q).obj M) ((pt_closed k).onto p) y
  apply (curve_res_kernel c (k := k) M q p r x).mp
  exact (curve_inverse c sq M q p h m x).symm.trans
    ((congrArg (curveEquiv c sq M q p h m).symm hy).trans (map_zero _))
end BaseChange
end Oka.Grauert.AnalyticSpace
