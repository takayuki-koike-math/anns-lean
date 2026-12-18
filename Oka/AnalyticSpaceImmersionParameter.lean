module

public import Oka.AnalyticSpaceImmersionUnitPull
public import Oka.CurveParameterIdeal
public import Oka.TraceReductionExact

/-! On a smooth curve the restriction to the scheme-theoretic fibre is the cokernel of multiplication by a parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf Oka.Grauert.AnalyticSpace
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.ClosedImmersion
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 117000
open BaseChange ComplexStalk StalkModule
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable [SecondCountableTopology Y] {B : Functions Y}
variable (c : Curve.Coordinate B)
variable {W X : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ ofReduced c.atlas}
variable {y : ofReduced c.atlas} (s : IsPullback j g f (pointIn y))
variable (M : SheafOfModules.{0} X.R)

include s
theorem parameter_kernel (x : X) (a : G X.scalars M x) :
    morph X.scalars x (Ringed.unit j.lift.σ M) a = 0 ↔
      morph X.scalars x (Parameter.proj f.lift M (c.parameter y)) a = 0 :=
  ((unit_presents_fibre M s).2 x a).trans
    ((Curve.parameter_presents c f.lift M X.scalars y).2 x a).symm

theorem parameter_zero :
    Parameter.times X.T M (Transfer.pull f.lift.σ ⊤ (c.parameter y)) ≫
      Ringed.unit j.lift.σ M = 0 := by
  apply IdealFamily.zero X.scalars
  intro x a
  rw [ComplexStalk.comp,parameter_kernel c s M]
  exact (ComplexStalk.exact X.scalars x
    (ShortComplex.exact_cokernel (Parameter.times X.T M (Transfer.pull f.lift.σ ⊤
      (c.parameter y)))) _).mpr ⟨a,rfl⟩

abbrev parameterRow := ShortComplex.mk
  (Parameter.times X.T M (Transfer.pull f.lift.σ ⊤ (c.parameter y)))
    (Ringed.unit j.lift.σ M) (parameter_zero c s M)

theorem parameter_exact : (parameterRow c s M).Exact := by
  apply TraceReduction.exact_of_stalk X.scalars
  intro x a
  exact (parameter_kernel c s M x a).trans (ComplexStalk.exact X.scalars x
    (ShortComplex.exact_cokernel
      (Parameter.times X.T M (Transfer.pull f.lift.σ ⊤ (c.parameter y)))) a)

theorem parameter_short (r : Parameter.Regular f.lift M (c.parameter y)) :
    (parameterRow c s M).ShortExact :=
  ShortComplex.ShortExact.mk' (parameter_exact c s M) r ((pt_closed _).stable s |>.unit_epi M)
end Oka.Grauert.AnalyticSpace.ClosedImmersion
