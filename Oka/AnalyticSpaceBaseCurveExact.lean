module

public import Oka.AnalyticSpaceBaseCurveKernel
public import Oka.ShortLinear

/-! The cokernel of the point comparison is the kernel of the parameter in the next direct-image stalk. -/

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

abbrev curveBoundary :=
  morph c.atlas.scalars (k.base p)
    (Parameter.connecting f.lift M (c.parameter (k.base p)) q r)

theorem boundary_zero (x : G c.atlas.scalars (restricted c (f := f) (k := k) M q p) (k.base p)) :
    curveBoundary c (k := k) M q p r x = 0 ↔
      ∃ y, curveRes c (f := f) (k := k) M q p y = x :=
  ComplexStalk.exact c.atlas.scalars (k.base p)
    (Parameter.middle_exact f.lift M _ q r).exact x

theorem boundary_image (x : G c.atlas.scalars ((image f (q+1)).obj M) (k.base p)) :
    Curve.mult c ((image f (q+1)).obj M) (k.base p) x = 0 ↔
      ∃ y, curveBoundary c (k := k) M q p r y = x :=
  ComplexStalk.exact c.atlas.scalars (k.base p)
    (Parameter.right_exact f.lift M _ q r).exact x

def obstruction :
    G pt.scalars ((image g q).obj ((pull j).obj M)) p →ₗ[ℂ]
      (Curve.mult c ((image f (q+1)).obj M) (k.base p)).ker :=
  LinearMap.codRestrict _ ((curveBoundary c (k := k) M q p r).comp
    (curveEquiv c sq M q p h m).symm.toLinearMap) fun _ =>
    (boundary_image c (k := k) M q p r _).mpr ⟨_,rfl⟩

theorem curve_exact :
    ShortLinear (curveMap c sq M q p) (obstruction c sq M q p h m r) := by
  refine ⟨curve_injective c sq M q p h m r,?_,?_⟩
  · intro x
    let v := curveEquiv c sq M q p h m
    have a : obstruction c sq M q p h m r x = 0 ↔
        curveBoundary c (k := k) M q p r (v.symm x) = 0 :=
      ⟨fun t => congrArg Subtype.val t,fun t => Subtype.ext t⟩
    rw [a,boundary_zero]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨unitLinear k p _ y,v.symm.injective
        ((curve_inverse c sq M q p h m y).trans hy)⟩
    rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := unit_onto k p ((image f q).obj M) ((pt_closed k).onto p) y
    exact ⟨z,(curve_inverse c sq M q p h m z).symm⟩
  intro x
  obtain ⟨y,hy⟩ := (boundary_image c (k := k) M q p r x.val).mp x.property
  let v := curveEquiv c sq M q p h m
  exact ⟨v y,Subtype.ext ((congrArg (curveBoundary c (k := k) M q p r)
    (v.symm_apply_apply y)).trans hy)⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
