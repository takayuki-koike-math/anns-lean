module

public import Oka.AnalyticSpaceOpenSpace
public import Oka.LocalBaseRestriction

/-! The morphism over an open part of the target, with the restriction of its lift and the corresponding fibrewise flatness tests. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.OpenPart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule RegularSequence Locality Stein.Open AnalyticChart
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable (f M) (D : Opens Y)

theorem linear_over :
    Preserves (openLift f.lift D) (subScalars (pre f.base D) X.scalars)
      (subScalars D Y.scalars) := by
  apply (preserves_iff _).mpr
  intro w
  change ρ X.R (eq_pre D f.base ⊤).le
    (Transfer.pull f.lift.σ (Open.up D ⊤) (ρ Y.R le_top (Y.scalars w))) =
    ρ X.R le_top (X.scalars w)
  rw [← Transfer.pull_res,(preserves_iff _).mp f.linear,Transfer.rr]
  rfl

def over : space (pre f.base D) ⟶ space D :=
  ⟨Locality.part f.base D,sub_map f.hol D,openLift f.lift D,linear_over f D⟩

theorem over_point (z : pre f.base D) :
    (over f D).base z = (⟨f.base z.val,z.property⟩ : D) := rfl

theorem over_flat (z : pre f.base D) :
    FlatOver (over f D).lift (Open.restrict (pre f.base D) M) (space (pre f.base D)).scalars z ↔
      FlatOver f.lift M X.scalars z.val :=
  LocalBase.relative f.lift M D X.scalars z

theorem over_along (y : D) :
    FlatAlong (over f D).lift (Open.restrict (pre f.base D) M) y (space (pre f.base D)).scalars ↔
      FlatAlong f.lift M y.val X.scalars :=
  LocalBase.along f.lift M D X.scalars y
end Oka.Grauert.AnalyticSpace.OpenPart
