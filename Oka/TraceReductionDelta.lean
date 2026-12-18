module

public import Oka.TraceReductionTransition

/-! With flat quotient the boundary maps of all reductions commute with one another and the initial boundary. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily RegularSequence StalkModule StalkRing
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
variable {C C' : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact) (l : Local P) (x : X)
variable (k : ∀ x, f x ∈ zeros P → FlatOver u C.X₃ d x)

abbrev delta (n : ℕ) :
    TraceTower.level u q p d P C.X₃ n →ₗ[stalk S p] TraceTower.level u (q+1) p d P C.X₁ n :=
  TraceLong.delta u q p (powers u d h l k n)

theorem delta_send (n : ℕ) (x : TraceTower.H u.σ p C.X₃ q) :
    delta u q p d h l k n (TraceTower.send u q p d P C.X₃ n x) =
      TraceTower.send u (q+1) p d P C.X₁ n (TraceLong.delta u q p h x) :=
  fibreBoundary_natural f p h (powers u d h l k n) q (project u d (l.pow D n) C) x

theorem delta_down {n m : ℕ} (e : n ≤ m) (x : TraceTower.level u q p d P C.X₃ m) :
    delta u q p d h l k n (TraceTower.down u q p d C.X₃ l e x) =
      TraceTower.down u (q+1) p d C.X₁ l e (delta u q p d h l k m x) :=
  fibreBoundary_natural f p (powers u d h l k m) (powers u d h l k n) q (down u d l e C) x

def boundary : TraceTower.threads u q p d C.X₃ l →ₗ[stalk S p] TraceTower.threads u (q+1) p d C.X₁ l where
  toFun x := ⟨fun n => delta u q p d h l k n (x.val n), by
    intro n m e
    exact (delta_down u q p d h l k e (x.val m)).symm.trans
      (congrArg (delta u q p d h l k n) (x.property e))⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (delta u q p d h l k n) _ _)
  map_smul' z x := Subtype.ext (funext fun n => map_smul (delta u q p d h l k n) z _)
end Oka.Grauert.TraceReduction
