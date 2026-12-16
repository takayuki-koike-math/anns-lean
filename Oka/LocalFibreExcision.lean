module

public import Oka.LocalFibreSheaf

/-! Identification of each derived stalk of a truncation with cohomology on the fixed fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)


abbrev stalkPiece (n : ℕ) := E (openLift u P.U) q (subScalars P.U c) P.x (truncation u M p P n)

include a hp in
omit [T1Space Y] in
theorem supported (n : ℕ) : Serre.OverPoint (part f P.U) P.x (truncation u M p P n) :=
  Adic.overPoint (openLift u P.U) (localSource (f := f) M P.U) P.x P.list (sub_atlas a (pre f P.U)) hp n

def excision (n : ℕ) : stalkPiece u M q c p P n ≃ₗ[ℂ] ↥(cohomology u M q c p P n) :=
  Canonical.via (openLift u P.U).σ (supported u M p P a hp n) q (subScalars P.U c)
    (fibreInc_closed f P.U P.x) (fibreInc_range f P.U P.x (supported u M p P a hp n))

theorem commute (k n : ℕ) (v : stalkPiece u M q c p P (k+n)) :
    transition u M q c p P k n (excision u M q c p P a hp (k+n) v) =
      excision u M q c p P a hp n ((images (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list).arrows k n v) :=
  (Canonical.via_natural_map (reduction u M p P k n) (openLift u P.U).σ
    (supported u M p P a hp (k+n)) (supported u M p P a hp n) q (subScalars P.U c)
    (fibreInc_closed f P.U P.x) (fibreInc_range f P.U P.x (supported u M p P a hp (k+n)))
    (fibreInc_range f P.U P.x (supported u M p P a hp n)) v).symm

def excisionEquiv : directSystem u M q c p P ≃ₗ[ℂ] compatible u M q c p P :=
  Tower.liftEquiv (excision u M q c p P a hp) (commute u M q c p P a hp)

def onFibre : completion u M q c p I →ₗ[ℂ] compatible u M q c p P :=
  (excisionEquiv u M q c p P a hp).toLinearMap.comp (compare u M q c p P)

def specialize (n : ℕ) : E u q c p M →ₗ[ℂ] ↥(cohomology u M q c p P n) :=
  (excision u M q c p P a hp n).toLinearMap.comp
    ((toCut (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed P.list n)).comp
      (germOpen u M q c p P).toLinearMap)

theorem onFibre_into (v : E u q c p M) (n : ℕ) :
    (onFibre u M q c p P a hp (toCompletion u M q c p I v)).val n =
      specialize u M q c p P a hp n v :=
  congrArg (excision u M q c p P a hp n) (compare_into u M q c p P v n)

end Oka.Grauert.LocalAdic
