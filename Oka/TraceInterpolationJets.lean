module

public import Oka.TraceRestrictionStein

/-! Finite-order restrictions are ordinary pullbacks of the classes in the quotient sheaves. Reduction factors through the corresponding power on the fibre cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceRestriction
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

abbrev value (f : TopCat.of X ⟶ TopCat.of Y) (q : ℕ) (p : Y) (M : SheafOfModules.{0} R) :=
  TraceRestriction.restrict f p M q

abbrev jet (P : Ideals S) (M : SheafOfModules.{0} R) (n : ℕ) :
    (under M).H q →+ level u q p d P M n :=
  (send u q p d P M n).toAddMonoidHom.comp (value f q p M)

theorem jet_apply (n : ℕ) (x : (under M).H q) :
    jet u q p d P M n x =
      value f q p (piece u d P M n) (Sheaf.H.map (Canonical.mapAb (TraceTower.π u d P M n)) q x) :=
  (TraceRestriction.natural p (TraceTower.π u d P M n) q x).symm

theorem jet_down {n m : ℕ} (e : n ≤ m) (x : (under M).H q) :
    down u q p d M l e (jet u q p d P M m x) = jet u q p d P M n x :=
  send_down u q p d l e _

include l in
theorem jet_eq {n : ℕ} {x y : H u.σ p M q}
    (h : x - y ∈ multiples u q p M P n) :
    send u q p d P M n x = send u q p d P M n y :=
  congrArg (compare u q p d M l n) ((Submodule.Quotient.eq _).mpr h)
end Oka.Grauert.TraceInterpolation
