module

public import Oka.StalkGermIdeal

/-! The tower of quotients of a stalk is the one defined by the corresponding ideal in the analytic local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
variable (c) (M) (p)
variable (D : Thickening S B)
open Adic
variable (l : List (Coeff S ⊤)) (I : Ideal (stalk S p)) (hi : germIdeal p l = I)


include hi in
theorem powers_eq (n : ℕ) :
    let _ := StalkRing.ring D p
    let _ := Module.compHom (stalk S p) (constants c p)
    let _ := structureAt c M p
    let _ := tower c M p
    (I ^ n • (⊤ : Submodule (stalk S p) (G c M p))).restrictScalars ℂ =
      multiples D c p M (mixed l n) := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (constants c p)
  let _ := structureAt c M p
  let _ := tower c M p
  dsimp only
  rw [← hi,← germIdeal_power p D]
  ext x
  exact mem_germIdeal c M p D _ _

def localModel :
    let _ := StalkRing.ring D p
    let _ := Module.compHom (stalk S p) (constants c p)
    let _ := structureAt c M p
    let _ := tower c M p
    AdicCompletion I (G c M p) ≃ₗ[ℂ] completed D c p M l :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (constants c p)
  let _ := structureAt c M p
  let _ := tower c M p
  Tower.identified I (fun n => multiples D c p M (mixed l n))
    (powers_eq c M p D l I hi) (powers D c p M l).arrows (fun _ _ _ => rfl)

theorem localModel_of (x : G c M p) (n : ℕ) :
    let _ := StalkRing.ring D p
    let _ := Module.compHom (stalk S p) (constants c p)
    let _ := structureAt c M p
    let _ := tower c M p
    (localModel c M p D l I hi (AdicCompletion.of I (G c M p) x)).val n =
      Submodule.Quotient.mk x :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (constants c p)
  let _ := structureAt c M p
  let _ := tower c M p
  Tower.identified_of I (fun n => multiples D c p M (mixed l n))
    (powers_eq c M p D l I hi) (powers D c p M l).arrows (fun _ _ _ => rfl) x n
end Oka.Grauert.StalkModule
