module

public import Oka.TraceTowerLevels

/-! The inverse limit as a submodule over the base stalk, with projections and the canonical map from cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceIdeal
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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}

variable (M : SheafOfModules.{0} R) (l : Local P)
def threads : Submodule (StalkRing.stalk S p) (∀ n : ℕ, level u q p d P M n) where
  carrier := {x | ∀ {n m : ℕ} (e : n ≤ m), down u q p d M l e (x m) = x n}
  zero_mem' := fun {_ _} e => map_zero (down u q p d M l e)
  add_mem' {x y} hx hy := by
    intro n m e
    simp only [Pi.add_apply,map_add,hx e,hy e]
  smul_mem' z x hx := by
    intro n m e
    simp only [Pi.smul_apply,map_smul,hx e]

def ev (n : ℕ) :
    threads u q p d M l →ₗ[StalkRing.stalk S p] level u q p d P M n where
  toFun x := x.val n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compatible (e : n ≤ m) (x : threads u q p d M l) :
    down u q p d M l e (ev u q p d M l m x) = ev u q p d M l n x :=
  x.property e

theorem ext {x y : threads u q p d M l}
    (h : ∀ n, ev u q p d M l n x = ev u q p d M l n y) :
    x = y :=
  Subtype.ext (funext h)

def into : H u.σ p M q →ₗ[StalkRing.stalk S p] threads u q p d M l where
  toFun x := ⟨fun n => send u q p d P M n x, fun {_ _} e => send_down u q p d l e x⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)
  map_smul' z x := Subtype.ext (funext fun _ => map_smul _ z x)

theorem ev_into (n : ℕ) (x : H u.σ p M q) :
    ev u q p d M l n (into u q p d M l x) = rightMap f p (π u d P M n) q x := rfl
end Oka.Grauert.TraceTower
