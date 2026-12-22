module

public import Oka.HyperActionCongruence
public import Oka.HyperAnalyticChange
public import Oka.AnalyticSpacePasteChange

/-! The canonical underived analytic squares paste, and the two orderings of the three derived direct images agree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 171000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
open BaseSquare
attribute [local instance] Hyper.direct_left Hyper.direct_comparison back_additive
variable (s : IsPullback j g f k) (w : IsPullback d b g i)
variable {U : CochainComplex.Plus (SheafOfModules.{0} W.R)}
variable {V : CochainComplex.Plus (SheafOfModules.{0} T.R)}

def outerDirectSquare :
    (Transfer.direct d.lift.σ ⋙ Transfer.direct j.lift.σ) ⋙ Transfer.direct f.lift.σ ≅
      Transfer.direct b.lift.σ ⋙ (Transfer.direct i.lift.σ ⋙ Transfer.direct k.lift.σ) := by
  let r := directSquare (commutes (w.paste_horiz s).w)
  exact r

include s w in
theorem analytic_pastes :
    Pastes (L := Transfer.direct d.lift.σ) (J := Transfer.direct j.lift.σ)
      (F := Transfer.direct f.lift.σ) (G := Transfer.direct g.lift.σ)
      (H := Transfer.direct b.lift.σ) (R := Transfer.direct i.lift.σ)
      (P := Transfer.direct k.lift.σ)
      (directSquare (commutes s.w)) (directSquare (commutes w.w))
      (outerDirectSquare s w) := by
  intro M
  change forward (commutes (w.paste_horiz s).w) M =
    forward (commutes s.w) ((Transfer.direct d.lift.σ).obj M) ≫
      (Transfer.direct k.lift.σ).map (forward (commutes w.w) M)
  ext A x
  exact (rst_rst M (inc (commutes w.w) (pre k.base A.unop))
    (pre_le d.base (inc (commutes s.w) A.unop)) x).symm

def overComplex (j : W ⟶ X) (d : T ⟶ W)
    (a : K ⟶ (Transfer.direct j.lift.σ).mapCochainComplexPlus.obj U)
    (v : U ⟶ (Transfer.direct d.lift.σ).mapCochainComplexPlus.obj V) :
    K ⟶ (Transfer.direct (d ≫ j).lift.σ).mapCochainComplexPlus.obj V :=
  a ≫ (Transfer.direct j.lift.σ).mapCochainComplexPlus.map v

set_option maxHeartbeats 275000 in
theorem exchange_horizontal
    (a : K ⟶ (Transfer.direct j.lift.σ).mapCochainComplexPlus.obj U)
    (v : U ⟶ (Transfer.direct d.lift.σ).mapCochainComplexPlus.obj V) (n : ℤ) :
    ringedExchange (commutes (w.paste_horiz s).w) (overComplex j d a v) n =
      overComp k i (ringedExchange (commutes s.w) a n)
        (ringedExchange (commutes w.w) v n) := by
  let _ : IsIso (Hyper.comparison (Transfer.direct d.lift.σ ⋙ Transfer.direct j.lift.σ)
      (Transfer.direct f.lift.σ)) := Hyper.direct_comparison (d ≫ j).lift.σ f.lift.σ
  let _ : IsIso (Hyper.comparison (Transfer.direct b.lift.σ)
      (Transfer.direct i.lift.σ ⋙ Transfer.direct k.lift.σ)) :=
    Hyper.direct_comparison b.lift.σ (i ≫ k).lift.σ
  let c := a ≫ (Transfer.direct j.lift.σ).mapCochainComplexPlus.map v
  have E := act_paste (K := K) (U := U) (V := V)
      (L := Transfer.direct d.lift.σ) (J := Transfer.direct j.lift.σ)
      (F := Transfer.direct f.lift.σ) (G := Transfer.direct g.lift.σ)
      (H := Transfer.direct b.lift.σ) (R := Transfer.direct i.lift.σ)
      (P := Transfer.direct k.lift.σ)
      (directSquare (commutes s.w)) (directSquare (commutes w.w))
      (outerDirectSquare s w) a v c (analytic_pastes s w) rfl n
  exact E
end Oka.Grauert.AnalyticSpace.Cohomology
