module

public import Oka.StalkImageOpen
public import Oka.LocalEquations

/-! A presentation of the completed higher direct image stalk by local equations, with the value on germs. -/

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



abbrev completion (I : Ideal (stalk S p)) := complete c (Parameter.image u M q) p D I
abbrev toCompletion (I : Ideal (stalk S p)) := into c (Parameter.image u M q) p D I

def germOpen : E u q c p M ≃ₗ[ℂ] localE u M q c P.U P.x :=
  (imageOpen u M q c P.U P.x).symm

def localize : completion u M q c p I ≃ₗ[ℂ]
    complete (subScalars P.U c) (localImage u M q P.U) P.x (openThick D P.U) P.ideal :=
  (completeOpen u M q c P.U P.x P.ideal I P.eq).symm

theorem localize_into (v : E u q c p M) :
    localize u M q c p P (toCompletion u M q c p I v) =
      into (subScalars P.U c) (localImage u M q P.U) P.x (openThick D P.U) P.ideal
        (germOpen u M q c p P v) := by
  let t := completeOpen u M q c P.U P.x P.ideal I P.eq
  apply t.injective
  have eq := completeOpen_into u M q c P.U P.x P.ideal I P.eq (germOpen u M q c p P v)
  rw [germOpen,LinearEquiv.apply_symm_apply] at eq
  exact (t.apply_symm_apply _).trans eq.symm

def model : completion u M q c p I ≃ₗ[ℂ] completed (openThick D P.U) (subScalars P.U c) P.x (localImage u M q P.U) P.list :=
  (localize u M q c p P).trans (completeEquiv _ _ _ _ P.list P.ideal rfl)

theorem model_into (v : E u q c p M) (n : ℕ) :
    (model u M q c p P (toCompletion u M q c p I v)).val n =
      Submodule.Quotient.mk (germOpen u M q c p P v) := by
  rw [model,LinearEquiv.trans_apply,localize_into]
  exact completeEquiv_into _ _ _ _ _ _ _ _ _

abbrev directSystem := formalImages (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list

def compare : completion u M q c p I →ₗ[ℂ] directSystem u M q c p P :=
  (Adic.formal (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list).comp
    (model u M q c p P).toLinearMap

theorem compare_into (v : E u q c p M) (n : ℕ) :
    (compare u M q c p P (toCompletion u M q c p I v)).val n =
      toCut (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed P.list n) (germOpen u M q c p P v) := by
  change Adic.compare (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x (mixed P.list n)
    ((model u M q c p P (toCompletion u M q c p I v)).val n) = _
  rw [model_into,compare_mk]

end Oka.Grauert.LocalAdic
