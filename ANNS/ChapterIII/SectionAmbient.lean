module

public import ANNS.ChapterIII.SectionPullWindows
public import Oka.AnalyticSpaceProductReduced
public import Oka.CutScalarPull
public import Oka.CutCoherent

/-! # III.2.166. Ambient coefficient spaces and pullbacks on reduced products -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

/-- A reduced ambient space. An affine open can be used for the coefficient presentations.
    Products are useful even for comparing two presentations on a nonreduced source. -/
structure Ambient where
  carrier : Type
  [top : TopologicalSpace carrier]
  [sep : T2Space carrier]
  [lc : LocallyCompactSpace carrier]
  [sc : SecondCountableTopology carrier]
  A : Functions carrier
  atlas : Atlas A
  [charts : Charts.Context A]

attribute [scoped instance] Ambient.top Ambient.sep Ambient.lc Ambient.sc Ambient.charts

namespace Ambient

instance : CoeSort Ambient Type := ⟨carrier⟩

abbrev obj (P : Ambient) : AnalyticSpace := ofReduced P.atlas

abbrev functions (P : Ambient) (D : Opens P) := Coeff P.A.R D

def product (P Q : Ambient) : Ambient where
  carrier := P × Q
  A := Cartesian.product P.atlas Q.atlas
  atlas := Cartesian.atlas P.atlas Q.atlas
  charts := (scalar_context (Cartesian.atlas P.atlas Q.atlas)).some

variable {P Q : Ambient} {D : Opens P} {B : Opens Q}

abbrev changeCoeff (f : P.obj ⟶ Q.obj) (k : D ≤ pre f.base B) :
    Q.functions B →+* P.functions D :=
  (ρ P.A.R k).comp (pull f.lift.σ B)

theorem change_eval (f : P.obj ⟶ Q.obj) (k : D ≤ pre f.base B) (x : D)
    (a : Q.functions B) :
    P.A.ev x (changeCoeff f k a) = Q.A.ev ⟨f.base x.val,k x.property⟩ a := by
  exact (P.A.res k x (pull f.lift.σ B a)).trans
    ((congrArg (P.A.ev ⟨x.val,k x.property⟩) (f.lift.square B a)).trans (f.hol.ev a _))

/-- This works for the scalar topologies already constructed on the two models. -/
theorem continuous_change (f : P.obj ⟶ Q.obj) (k : D ≤ pre f.base B) :
    Continuous (changeCoeff f k) := by
  apply Charts.test_cont (Charts.scalars Q.A B) (changeCoeff f k).toAddMonoidHom
  intro _ x
  change Continuous (fun a => P.A.ev x (changeCoeff f k a))
  simp only [change_eval]
  exact Charts.cont_ev _

end Ambient

end ANNS.ChapterIII.SectionTopology
