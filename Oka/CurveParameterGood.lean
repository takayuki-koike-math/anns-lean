module

public import Oka.CurveParameterSurjective
public import Oka.TraceChangePoint

/-! The trace specialization test and the ordinary fibre comparison agree on a smooth coordinate curve with regular parameter action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan StalkRing StalkModule RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (d : ℂ →+* Coeff R ⊤) (p : Y)

theorem trace_iff [T2Space X] (hf : ProperSupport f M)
    (m : M.IsFiniteType) (h : ∀ y, Parameter.Regular u M (c.parameter y)) :
    TraceChange.Good u q p d M ↔ FibreComparison c u M q a p := by
  exact (TraceChange.map_onto u q c.atlas.scalars p hf
    (TraceChange.proper_epi hf (toClosed u d {p} M)) (toClosed u d {p} M)).trans
    (closed_iff c u M q a d p m h)
end Oka.Grauert.Curve
