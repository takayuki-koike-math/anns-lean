module

public import Oka.CompletedActionLevels

/-! The entrywise completed scalar action preserves compatible systems and extends the original action. -/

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

abbrev levels (n : ℕ) : Module (baseRing D p P) (level u q p d P M n) :=
  onLevel u q p d l M n

def systems :
    let _ : ∀ n, Module (baseRing D p P) (level u q p d P M n) := levels u q p d l M
    Submodule (baseRing D p P) (∀ n, level u q p d P M n) :=
  let _ : ∀ n, Module (baseRing D p P) (level u q p d P M n) := levels u q p d l M
  { carrier := (threads u q p d M l).carrier
    zero_mem' := (threads u q p d M l).zero_mem
    add_mem' := fun hx hy => (threads u q p d M l).add_mem hx hy
    smul_mem' := by
      intro z x hx n m e
      exact (down_smul u q p d l M e z (x m)).trans (congrArg (z • ·) (hx e)) }

@[instance_reducible] def onThreads :
    Module (baseRing D p P) (threads u q p d M l) :=
  let _ : ∀ n, Module (baseRing D p P) (level u q p d P M n) := levels u q p d l M
  inferInstanceAs (Module (baseRing D p P) ↥(systems u q p d l M))

theorem ev_smul (z : baseRing D p P) (x : threads u q p d M l) (n : ℕ) :
    let _ := onThreads u q p d l M
    let _ := onLevel u q p d l M n
    ev u q p d M l n (z • x) = z • ev u q p d M l n x := rfl

theorem ev_repr (z : baseRing D p P) (a : stalk S p) (x : threads u q p d M l) (n : ℕ) :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    Represents (P p) z a n → ev u q p d M l n (z • x) = a • ev u q p d M l n x :=
  level_act u q p d l M z a (ev u q p d M l n x)

theorem of_smul (a : stalk S p) (x : threads u q p d M l) :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    AdicCompletion.of (P p) _ a • x = a • x := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  apply TraceTower.ext
  intro n
  exact (ev_repr u q p d l M _ a x n rfl).trans (map_smul (ev u q p d M l n) a x).symm
end Oka.Grauert.CompletedAction
