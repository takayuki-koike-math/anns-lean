module

public import Oka.StalkAdicModel
public import Oka.AdicTransport

/-! The completion of the actual module stalk over its analytic local ring, as a complex vector space. -/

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



def complete (I : Ideal (stalk S p)) : ModuleCat.{0} ℂ :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (constants c p)
  let _ := structureAt c M p
  let _ := tower c M p
  ModuleCat.of ℂ (AdicCompletion I (G c M p))

def into (I : Ideal (stalk S p)) : G c M p →ₗ[ℂ] complete c M p D I :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (constants c p)
  let _ := structureAt c M p
  let _ := tower c M p
  (AdicCompletion.of I (G c M p)).restrictScalars ℂ

theorem separated (b : Atlas B) (hM : M.IsFiniteType)
    (I : Ideal (stalk S p)) (hi : I ≠ ⊤) : Function.Injective (into c M p D I) :=
  injective c M p D b hM I hi

abbrev hat := complete c M p D (maximal D p)
abbrev toHat := into c M p D (maximal D p)

theorem toHat_injective (b : Atlas B) (hM : M.IsFiniteType) :
    Function.Injective (toHat c M p D) :=
  maximal_injective c M p D b hM

def completeEquiv (l : List (Coeff S ⊤)) (I : Ideal (stalk S p)) (hi : germIdeal p l = I) :
    complete c M p D I ≃ₗ[ℂ] Adic.completed D c p M l :=
  localModel c M p D l I hi

theorem completeEquiv_into (l : List (Coeff S ⊤)) (I : Ideal (stalk S p))
    (hi : germIdeal p l = I) (x : G c M p) (n : ℕ) :
    (completeEquiv c M p D l I hi (into c M p D I x)).val n = Submodule.Quotient.mk x :=
  localModel_of c M p D l I hi x n

end Oka.Grauert.StalkModule
