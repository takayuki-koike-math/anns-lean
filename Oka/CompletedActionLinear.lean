module

public import Oka.CompletedActionThreads

/-! Linearity of the canonical map to the inverse limit over the completed local ring. -/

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

theorem map_smul (z : baseRing D p P) (x : completion u q p M P) :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    TraceTower.comparison u q p d M l (z • x) =
      z • TraceTower.comparison u q p d M l x := by
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  apply TraceTower.ext
  intro n
  exact compare (P p) (TraceTower.compare u q p d M l n)
    (annihilated u q p d l M n) z x

def comparison :
    let _ := StalkRing.ring D p
    let _ := onThreads u q p d l M
    completion u q p M P →ₗ[baseRing D p P] threads u q p d M l :=
  let _ := StalkRing.ring D p
  let _ := onThreads u q p d l M
  { toFun := TraceTower.comparison u q p d M l
    map_add' := (TraceTower.comparison u q p d M l).map_add
    map_smul' := map_smul u q p d l M }

theorem comparison_apply (x : completion u q p M P) :
    comparison u q p d l M x = TraceTower.comparison u q p d M l x := rfl

theorem evaluation (n : ℕ) (x : completion u q p M P) :
    ev u q p d M l n (comparison u q p d l M x) =
      TraceTower.compare u q p d M l n (jet u q p M P n x) := rfl

theorem map_of (x : TraceTower.H u.σ p M q) :
    comparison u q p d l M (TraceTower.of u q p M P x) = into u q p d M l x :=
  comparison_of u q p d M l x
end Oka.Grauert.CompletedAction
