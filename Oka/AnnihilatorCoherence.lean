module

public import Oka.AnnihilatorLocal
public import Oka.IdealSteinUnit

/-! The annihilator is a coherent ideal sheaf on a space with coherent structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkAnnihilator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk StalkModule StalkRing Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I J : Type} [Fintype I] [Fintype J]
variable {M N : SheafOfModules.{0} S}
variable {B : Functions Y} (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)

abbrev ideal (M : SheafOfModules.{0} S) : (SheafOfModules.unit S).Submodule :=
  IdealFamily.idealSheaf c (atPoint c M)

include D

theorem coherent (hr : Coherent S (SheafOfModules.unit S)) (h : Coherent S M) :
    Coherent S (ideal c M).toSheafOfModules :=
  ((equations D c h).prescription c).coherent c hr

theorem quotient (hr : Coherent S (SheafOfModules.unit S)) (h : Coherent S M) :
    Coherent S (cokernel (ideal c M).ι) :=
  cokernel_coherent _ (coherent D c hr h).1 hr
end Oka.Grauert.StalkAnnihilator
