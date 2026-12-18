module

public import Oka.TraceInterpolationRange

/-! The global evaluation on the closed fibre, using the quotient by the maximal ideal followed by actual inverse-image restriction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower RegularSequence TraceInterpolation
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)

abbrev closed (M : SheafOfModules.{0} R) :
    (under M).H q →+ target f p (closedCoefficients u d {p} M) q :=
  (TraceChange.specialize u q p d M).comp (value f q p M)

theorem closed_apply (x : (under M).H q) :
    closed u q p d M x = TraceRestriction.restrict f p (closedCoefficients u d {p} M) q
      (Sheaf.H.map (Canonical.mapAb (toClosed u d {p} M)) q x) :=
  (TraceRestriction.natural p (toClosed u d {p} M) q x).symm

def first (M : SheafOfModules.{0} R) :
    (level u q p d (TraceFormal.pointIdeal D p) M 1) ≃+
      target f p (closedCoefficients u d {p} M) q :=
  (TraceBase.congr u q c p d M (TraceStability.power_one (TraceFormal.pointIdeal D p) D)).toAddEquiv

theorem first_jet (x : (under M).H q) :
    first u q c p d M (pointJet u q p d M 1 x) = closed u q p d M x :=
  TraceBase.congr_out u q c p d (TraceStability.power_one (TraceFormal.pointIdeal D p) D)
    (value f q p M x)

theorem first_send (v : H u.σ p M q) :
    first u q c p d M (send u q p d (TraceFormal.pointIdeal D p) M 1 v) =
      TraceChange.specialize u q p d M v :=
  TraceBase.congr_out u q c p d (TraceStability.power_one (TraceFormal.pointIdeal D p) D) v
end Oka.Grauert.FibreInterpolation
