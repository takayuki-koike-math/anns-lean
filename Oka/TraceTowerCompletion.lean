module

public import Oka.TraceTowerReduction

/-! The canonical base-stalk-linear comparison from the actual adic completion of fibre cohomology to the inverse system. -/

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

abbrev completion (P : Ideals S) :=
  let _ := StalkRing.ring D p
  AdicCompletion (P p) (H u.σ p M q)

abbrev jet (P : Ideals S) (n : ℕ) :
    completion u q p M P →ₗ[StalkRing.stalk S p] residue u q p M P n :=
  let _ := StalkRing.ring D p
  AdicCompletion.eval (P p) (H u.σ p M q) n

abbrev of (P : Ideals S) :
    H u.σ p M q →ₗ[StalkRing.stalk S p] completion u q p M P :=
  let _ := StalkRing.ring D p
  AdicCompletion.of (P p) (H u.σ p M q)

def comparison : completion u q p M P →ₗ[StalkRing.stalk S p] threads u q p d M l where
  toFun x := ⟨fun n => compare u q p d M l n (jet u q p M P n x), by
    intro n m e
    refine (compare_down u q p d M l e (jet u q p M P m x)).trans ?_
    exact congrArg (compare u q p d M l n) (x.property e)⟩
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add ((compare u q p d M l n).comp (jet u q p M P n)) x y
  map_smul' z x := by
    apply Subtype.ext
    funext n
    exact map_smul ((compare u q p d M l n).comp (jet u q p M P n)) z x

theorem evaluate (n : ℕ) (x : completion u q p M P) :
    ev u q p d M l n (comparison u q p d M l x) =
      compare u q p d M l n (jet u q p M P n x) := rfl

theorem comparison_of (x : H u.σ p M q) :
    comparison u q p d M l (of u q p M P x) = into u q p d M l x :=
  ext u q p d M l (fun _ => rfl)
end Oka.Grauert.TraceTower
