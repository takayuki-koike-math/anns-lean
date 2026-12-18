module

public import Oka.TraceTensorAction

/-! Fibrewise flatness and the ideal multiple on the geometric trace stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule RegularSequence IdealFamily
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
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} {v : M ⟶ N}
variable (x : Fiber f p)

theorem flat_point (k : FlatAlong u M p d) :
    let _ := StalkRing.ring D p
    Module.Flat (StalkRing.stalk S p) (atPoint u.σ p D d M x).A := by
  rcases x with ⟨x,hx⟩
  change f x = p at hx
  subst p
  exact k x rfl

theorem flat (k : FlatAlong u M p d) :
    let _ := StalkRing.ring D p
    FibreTensor.Flat (action u.σ p D d M q) :=
  fun y => flat_point u p d y k

theorem member (P : Ideals S) (y : G d M x.val) :
    let _ := StalkRing.ring D p
    y ∈ part d (IdealFamily.pulled u P) M x.val ↔
      (show (atPoint u.σ p D d M x).A from y) ∈
        P p • (⊤ : Submodule (StalkRing.stalk S p) (atPoint u.σ p D d M x).A) := by
  rcases x with ⟨x,hx⟩
  change f x = p at hx
  subst p
  exact TraceReduction.mem u d x P y
end Oka.Grauert.TraceTensor
