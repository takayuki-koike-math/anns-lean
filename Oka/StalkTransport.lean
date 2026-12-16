module

public import Oka.StalkCompletion
public import Oka.StalkOpenEquiv

/-! Transport of the completed module stalk and maximal ideals across open restrictions. -/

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

variable {Z : Type} [TopologicalSpace Z] {A : Functions Z}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable (d : ℂ →+* Coeff R ⊤) (L : SheafOfModules.{0} R) (y : Z) (T : Thickening R A)
variable (I : Ideal (stalk S p)) (J : Ideal (stalk R y))
variable (e : stalk S p ≃+* stalk R y) (t : G c M p ≃ₗ[ℂ] G d L y)
variable (hi : Ideal.map e I = J) (ht : ∀ a v, t (act a v) = act (e a) (t v))


def transport : complete c M p D I ≃ₗ[ℂ] complete d L y T J :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (constants c p)
  let _ := structureAt c M p
  let _ := tower c M p
  let _ := StalkRing.ring T y
  let _ := Module.compHom (stalk R y) (constants d y)
  let _ := structureAt d L y
  let _ := tower d L y
  Tower.transport I J e t hi ht

theorem transport_into (x : G c M p) :
    transport c M p D d L y T I J e t hi ht (into c M p D I x) = into d L y T J (t x) :=
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (constants c p)
  let _ := structureAt c M p
  let _ := tower c M p
  let _ := StalkRing.ring T y
  let _ := Module.compHom (stalk R y) (constants d y)
  let _ := structureAt d L y
  let _ := tower d L y
  Tower.transport_of I J e t hi ht x

open Locality Stein.Open

theorem maximal_open (U : Opens Y) (x : U) :
    Ideal.map (StalkRing.fromOpen S U x) (maximal (openThick D U) x) = maximal D x.val := by
  have h : maximal (openThick D U) x =
      Ideal.comap (StalkRing.fromOpen S U x) (maximal D x.val) := by
    ext a
    change StalkRing.eval (openThick D U) x a = 0 ↔
      StalkRing.eval D x.val (StalkRing.fromOpen S U x a) = 0
    rw [open_eval]
  rw [h,Ideal.map_comap_of_surjective _ (StalkRing.fromOpen S U x).surjective]

end Oka.Grauert.StalkModule
