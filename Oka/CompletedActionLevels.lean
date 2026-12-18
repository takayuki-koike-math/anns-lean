module

public import Oka.CompletedActionTorsion

/-! The completed local ring acts directly on each infinitesimal fibre. No properness or flatness is used. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompletedAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable (M : SheafOfModules.{0} R) {n m : ℕ}

abbrev baseRing (D : Thickening S B) (p : Y) (P : Ideals S) :=
  let _ := StalkRing.ring D p
  AdicCompletion (P p) (stalk S p)

include l in
theorem annihilated (n : ℕ) :
    let _ := StalkRing.ring D p
    P p ^ n ≤ Module.annihilator (stalk S p) (level u q p d P M n) :=
  TraceIdeal.annihilated u q p d M (l.pow D n)

@[instance_reducible] def onLevel (n : ℕ) :
    Module (baseRing D p P) (level u q p d P M n) :=
  let _ := StalkRing.ring D p
  torsion (P p) (n := n) (H := ↥(level u q p d P M n)) (annihilated u q p d l M n)

theorem level_act (z : baseRing D p P) (a : stalk S p) (x : level u q p d P M n) :
    let _ := StalkRing.ring D p
    let _ := onLevel u q p d l M n
    Represents (P p) z a n → z • x = a • x :=
  let _ := StalkRing.ring D p
  fun e => act (P p) (annihilated u q p d l M n) e x

theorem down_smul (e : n ≤ m) (z : baseRing D p P) (x : level u q p d P M m) :
    let _ := onLevel u q p d l M m
    let _ := onLevel u q p d l M n
    down u q p d M l e (z • x) = z • down u q p d M l e x :=
  let _ := StalkRing.ring D p
  linear (P p) (annihilated u q p d l M m) (annihilated u q p d l M n)
    (down u q p d M l e) z x
end Oka.Grauert.CompletedAction
