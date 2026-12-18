module

public import Oka.TraceTowerTransport

/-! Naturality of the comparison from the completion, before using the theorem on formal functions. -/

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

variable (v : M ⟶ N) (e : P ≤ Q)

def completed (e : P ≤ Q) :
    completion u q p M P →ₗ[StalkRing.stalk S p] completion u q p N Q where
  toFun x := ⟨fun n => transport u q p v e n (x.val n), by
    intro n m r
    exact (transport_down u q p v e r (x.val m)).trans
      (congrArg (transport u q p v e n) (x.property r))⟩
  map_add' x y := by
    let _ := StalkRing.ring D p
    apply AdicCompletion.ext (I := Q p) (M := H u.σ p N q)
    intro n
    exact map_add (transport u q p v e n) (x.val n) (y.val n)
  map_smul' z x := by
    let _ := StalkRing.ring D p
    apply AdicCompletion.ext (I := Q p) (M := H u.σ p N q)
    intro n
    exact map_smul (transport u q p v e n) z (x.val n)

theorem jet_completed (n : ℕ) (x : completion u q p M P) :
    jet u q p N Q n (completed u q p v e x) =
      transport u q p v e n (jet u q p M P n x) := rfl

theorem completed_of (x : H u.σ p M q) :
    completed u q p v e (of u q p M P x) = of u q p N Q (induced u.σ p q v x) := rfl

theorem completed_self (P : Ideals S) (x : completion u q p M P) :
    let _ := StalkRing.ring D p
    completed u q p v (le_refl P) x = AdicCompletion.map (P p) (induced u.σ p q v) x := by
  let _ := StalkRing.ring D p
  intro _
  apply AdicCompletion.ext (I := P p) (M := H u.σ p N q)
  intro n
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  exact ((congrArg (transport u q p v (le_refl P) n) hy.symm).trans
    (FormalComparison.reduce_map (P p) (induced u.σ p q v) hy.symm).symm)

theorem comparison_natural (l : Local P) (k : Local Q) (x : completion u q p M P) :
    map u q p d v l k e (comparison u q p d M l x) =
      comparison u q p d N k (completed u q p v e x) :=
  ext u q p d N k (fun n => natural u q p d v e l k n (jet u q p M P n x))
end Oka.Grauert.TraceTower
