module

public import Oka.StalkTransport
public import Oka.OpenLift

/-! The stalk of a higher direct image and its adic completion commute with open base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (U : Opens Y) (x : U)



abbrev localSource := Open.restrict (pre f U) M
abbrev localImage := Parameter.image (openLift u U) (localSource (f := f) M U) q
abbrev localE := G (subScalars U c) (localImage u M q U) x

def imageOpen : localE u M q c U x ≃ₗ[ℂ] E u q c x.val M :=
  (ofIso (subScalars U c) x (open_base_change u.σ U M q).symm).trans
    (StalkModule.fromOpen c (Parameter.image u M q) U x)

theorem imageOpen_act (z : stalk (Open.ring U S) x) (v : localE u M q c U x) :
    imageOpen u M q c U x (act z v) =
      act (StalkRing.fromOpen S U x z) (imageOpen u M q c U x v) := by
  exact (congrArg (StalkModule.fromOpen c (Parameter.image u M q) U x)
    (ofIso_act (subScalars U c) x (open_base_change u.σ U M q).symm z v)).trans
      (StalkModule.fromOpen_act c (Parameter.image u M q) U x z _)

variable (I : Ideal (stalk (Open.ring U S) x)) (J : Ideal (stalk S x.val))
variable (hi : Ideal.map (StalkRing.fromOpen S U x) I = J)

def completeOpen :
    complete (subScalars U c) (localImage u M q U) x (openThick D U) I ≃ₗ[ℂ]
      complete c (Parameter.image u M q) x.val D J :=
  StalkModule.transport _ _ _ _ _ _ _ _ I J (StalkRing.fromOpen S U x)
    (imageOpen u M q c U x) hi (imageOpen_act u M q c U x)

theorem completeOpen_into (v : localE u M q c U x) :
    completeOpen u M q c U x I J hi
        (into (subScalars U c) (localImage u M q U) x (openThick D U) I v) =
      into c (Parameter.image u M q) x.val D J (imageOpen u M q c U x v) :=
  StalkModule.transport_into _ _ _ _ _ _ _ _ I J (StalkRing.fromOpen S U x)
    (imageOpen u M q c U x) hi (imageOpen_act u M q c U x) v

def hatOpen : hat (subScalars U c) (localImage u M q U) x (openThick D U) ≃ₗ[ℂ]
    hat c (Parameter.image u M q) x.val D :=
  completeOpen u M q c U x _ _ (maximal_open D U x)

theorem hatOpen_symm (v : E u q c x.val M) :
    (hatOpen u M q c U x).symm (toHat c (Parameter.image u M q) x.val D v) =
      toHat (subScalars U c) (localImage u M q U) x (openThick D U)
        ((imageOpen u M q c U x).symm v) := by
  apply (hatOpen u M q c U x).injective
  rw [LinearEquiv.apply_symm_apply,hatOpen,toHat,completeOpen_into,LinearEquiv.apply_symm_apply]

end Oka.Grauert.Locality
