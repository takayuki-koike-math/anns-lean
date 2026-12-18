module

public import Oka.ClosedChangeStalk

/-! Identify the stalk of the sheaf comparison with the induced quotient map on higher direct image germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)

theorem at_quotient (l : List (Coeff S ⊤)) (x : residue D c p (Parameter.image u M q) l) :
    morph c p (comparison u q M l) (quotientStalk D c p _ l x) =
      Adic.compare u M q c p l x := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [quotientStalk_mk,← ComplexStalk.comp,factor]
  rfl

theorem stalk_iff (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :
    Function.Bijective (morph c p (comparison u q M l)) ↔
      Function.Bijective (Adic.compare u M q c p l) := by
  have h : ⇑(Adic.compare u M q c p l) =
      morph c p (comparison u q M l) ∘ quotientStalk D c p (Parameter.image u M q) l :=
    (funext (at_quotient u q c p l)).symm
  rw [h]
  exact (Function.Bijective.of_comp_iff _ (quotientStalk D c p _ l).bijective).symm

theorem comparison_iff (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :
    IsIso (comparison u q M l) ↔ ∀ y, Function.Bijective (Adic.compare u M q c y l) := by
  rw [iso_iff c]
  exact forall_congr' fun y => stalk_iff u q c y M l
end Oka.Grauert.ClosedChange
