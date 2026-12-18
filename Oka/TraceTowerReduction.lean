module

public import Oka.TraceTowerLimit

/-! Comparison on the quotients of the intrinsic module, compatible with the mathlib transition maps. -/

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

abbrev multiples (P : Ideals S) (n : ℕ) : Submodule (StalkRing.stalk S p) (H u.σ p M q) :=
  power D P n p • (⊤ : Submodule (StalkRing.stalk S p) (H u.σ p M q))

abbrev residue (P : Ideals S) (n : ℕ) := H u.σ p M q ⧸ multiples u q p M P n

def compare (n : ℕ) :
    residue u q p M P n →ₗ[StalkRing.stalk S p] level u q p d P M n :=
  TraceIdeal.reduce u q p d M (l.pow D n)

theorem compare_mk (n : ℕ) (x : H u.σ p M q) :
    compare u q p d M l n (Submodule.Quotient.mk x) = send u q p d P M n x := rfl

theorem compare_down (e : n ≤ m) (x : residue u q p M P m) :
    let _ := StalkRing.ring D p
    down u q p d M l e (compare u q p d M l m x) =
      compare u q p d M l n (AdicCompletion.transitionMap (P p) (H u.σ p M q) e x) := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact send_down u q p d l e y

theorem compare_iff (n : ℕ) :
    Function.Bijective (compare u q p d M l n) ↔
      TraceChange.Reduces u.σ p q (power D P n p) (π u d P M n) :=
  TraceIdeal.bijective u q p d (kills u p d M (l.pow D n))
end Oka.Grauert.TraceTower
