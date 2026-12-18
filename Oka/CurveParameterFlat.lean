module

public import Oka.CurveLocalRank
public import Oka.SmoothCurvePrincipalFlat
public import Oka.AnalyticStalkNoetherian
public import Oka.RegularAlong

/-! Regularity of a parameter on the coefficients implies relative flatness at points over the parameter centre. The source is allowed to be nonreduced. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan StalkRing StalkModule RegularSequence ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (d : ℂ →+* Coeff R ⊤) (p : Y)

theorem flat_at (x : X) (h : Function.Injective
    (scale T d M x (pull u.σ ⊤ (c.parameter (f x))))) :
    FlatOver u M d x := by
  let y := f x
  let _ := StalkRing.ring (unthick B) y
  let _ := StalkRing.isLocal (unthick B) c.atlas y
  let _ := StalkRing.reduced_noetherian c.atlas y
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  have e : Ideal.span {StalkRing.global B.R y (c.parameter y)} =
      IsLocalRing.maximalIdeal (stalk B.R y) :=
    (LocalRank.principal c y).symm.trans (StalkRing.maximal_eq (unthick B) c.atlas y)
  apply SmoothCurve.flat_of_injective e
  have l (s : G d M x) : StalkRing.global B.R y (c.parameter y) • s =
      scale T d M x (pull u.σ ⊤ (c.parameter y)) s := by
    change act (pullAt u x (StalkRing.global B.R (f x) (c.parameter y))) s = _
    rw [pullAt_global,global_act d M x T]
  simpa only [l] using h

theorem flat_of_regular (h : Parameter.Regular u M (c.parameter p)) :
    FlatAlong u M p d := by
  intro x e
  subst p
  exact flat_at c u M d x ((monic d _).mp h x)

theorem flat_everywhere (h : ∀ y, Parameter.Regular u M (c.parameter y)) (x : X) :
    FlatOver u M d x :=
  flat_of_regular c u M d (f x) (h _) x rfl
end Oka.Grauert.Curve
