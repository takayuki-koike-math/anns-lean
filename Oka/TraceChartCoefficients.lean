module

public import Oka.TraceChartIdentification

/-! The local quotient by all products at order n is the restriction of the quotient sheaf on X. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}
variable (l : Local P) {W : Equations S p (P p)} (w : Fits W)

variable (M : SheafOfModules.{0} R)
include l w in
theorem presentation (n : ℕ) :
    Presents (subScalars (Transfer.pre f W.U) d)
      (IdealFamily.pulled (openLift u W.U) (fun y => germIdeal y (mixed W.list n)))
      (restricted (f := f) W.U (TraceTower.π u d P M n)) := by
  rw [powers D w n]
  exact (TraceIdeal.presents d M ((l.pow D n).pulled u)).on_source u W.U d

def coeff (n : ℕ) :
    truncation u M p W n ≅ localSource (f := f) (TraceTower.piece u d P M n) W.U :=
  identification (openLift u W.U) (subScalars (Transfer.pre f W.U) d)
    (presentation u p d l w M n)

abbrev projection (W : Equations S p (P p)) (n : ℕ) :
    localSource (f := f) M W.U ⟶ truncation u M p W n :=
  Adic.out (openLift u W.U) (localSource (f := f) M W.U) (mixed W.list n)

@[reassoc]
theorem coeff_comm (n : ℕ) :
    projection u p M W n ≫ (coeff u p d l w M n).hom =
      restricted (f := f) W.U (TraceTower.π u d P M n) :=
  identifies (openLift u W.U) (subScalars (Transfer.pre f W.U) d)
    (presentation u p d l w M n)
end Oka.Grauert.TraceChart
