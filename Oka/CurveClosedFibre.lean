module

public import Oka.FibreBaseDimension
public import Oka.CurveInfinitesimal

/-! Comparison with ordinary cohomology on the actual closed fibre over a smooth curve. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


abbrev actual (p : Y) :=
  OnFibre.fibreDim u M (c.parameter p) q c.atlas.scalars p

abbrev actualThick (p : Y) (n : ℕ) :=
  OnFibre.fibreDim u M (c.parameter p ^ n) q c.atlas.scalars p

def FibreComparison (p : Y) : Prop :=
  let _ := OnFibre.scalar u M (c.parameter p) q c.atlas.scalars p
  Function.Bijective (OnFibre.changeMap u M (c.parameter p) q a c.atlas
    (c.only p) c.atlas.scalars)

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
include a in
theorem actual_eq : actual c u M q = numbers c u M q :=
  funext fun p => OnFibre.h_eq u M _ q a (c.only p) c.atlas.scalars

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
include a in
theorem actualThick_eq (p : Y) (n : ℕ) :
    actualThick c u M q p n = thickNumbers c u M q p n :=
  OnFibre.h_eq u M _ q a ((c.only p).power n) c.atlas.scalars

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
include h in
theorem comparison_equiv (p : Y) :
    FibreComparison c u M q a p ↔ BijectiveAt c u M q a p :=
  (OnFibre.iff_injective u M _ q a c.atlas (c.only p) c.atlas.scalars (h p)).trans
    (bijective_iff c u M q a h p).symm

include a hf hM in
theorem fibre_finite (p : Y) (n : ℕ) :
    let _ := OnFibre.scalar u M (c.parameter p ^ n) q c.atlas.scalars p
    FiniteDimensional ℂ ((OnFibre.restrict f p (fibre u M (c.parameter p ^ n))).H q) :=
  OnFibre.finite u M _ q a c.atlas ((c.only p).power n) c.atlas.scalars
    (by ext; rfl) hf hM

end Oka.Grauert.Curve
