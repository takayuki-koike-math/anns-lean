module

public import Oka.FormalLiftsOpen
public import Oka.PointFormalFunctions

/-! Functoriality of the comparison of derived stalks with those over the open set on which the ideal has been presented. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable {K L : SheafOfModules.{0} S} (U : Opens Y) (x : U)

theorem module_open (a : K ⟶ L) (v : G (subScalars U c) (Open.restrict U K) x) :
    StalkModule.fromOpen c L U x (morph (subScalars U c) x ((resF U S).map a) v) =
      morph c x.val a (StalkModule.fromOpen c K U x v) := by
  obtain ⟨W,_,hw,s,rfl⟩ := ComplexStalk.repr v (show x ∈ (⊤ : Opens U) from trivial)
  rw [morph_germ,StalkModule.fromOpen_germ,StalkModule.fromOpen_germ,morph_germ]
  rfl

abbrev cut : localSource (f := f) M U ⟶ localSource (f := f) N U :=
  (resF (pre f U) R).map w

theorem image_open (v : localE u M q c U x) :
    imageOpen u N q c U x
      (pushMap (openLift u U) q (subScalars U c) x (cut (f := f) w U) v) =
    pushMap u q c x.val w (imageOpen u M q c U x v) := by
  let k := subScalars U c
  change StalkModule.fromOpen c _ U x
    (morph k x (open_base_change u.σ U N q).inv
      (morph k x (((direct (partHom u.σ U)).rightDerived q).map ((resF (pre f U) R).map w)) v)) =
    morph c x.val (((direct u.σ).rightDerived q).map w) (StalkModule.fromOpen c _ U x
      (morph k x (open_base_change u.σ U M q).inv v))
  rw [← ComplexStalk.comp,open_inverse,ComplexStalk.comp]
  exact module_open c U x _ _

theorem germ_open (v : E u q c p M) :
    germOpen u N q c p P (pushMap u q c p w v) =
      pushMap (openLift u P.U) q (subScalars P.U c) P.x
        (cut (f := f) w P.U) (germOpen u M q c p P v) := by
  apply (imageOpen u N q c P.U P.x).injective
  rw [image_open]
  simp only [germOpen,LinearEquiv.apply_symm_apply]
end Oka.Grauert.FormalLifts
