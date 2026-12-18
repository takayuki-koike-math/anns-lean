module

public import Oka.FormalInterpolationCriterion

/-! A morphism of sheaves of rings and its action on stalks. The arrow is typed by its underlying continuous map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}

abbrev Arrow (R : TopCat.Sheaf RingCat.{0} (TopCat.of X))
    (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (f : TopCat.of X ⟶ TopCat.of Y) :=
  S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R

variable (σ : Arrow R S f)
open TopCat.Presheaf StalkRing
variable (x : X)

def scalar : stalk S (f x) →+* stalk R x :=
  ((stalkFunctor RingCat (f x)).map σ.hom ≫
    stalkPushforward RingCat f (StalkRing.presheaf R) x).hom

theorem scalar_germ (h : f x ∈ U) (t : Coeff S U) :
    scalar σ x (StalkRing.germ S h t) =
      StalkRing.germ R (show x ∈ pre f U from h) (pull σ U t) := by
  have h₁ := stalkFunctor_map_germ (F := StalkRing.presheaf S)
    (G := (pushforward RingCat f).obj (StalkRing.presheaf R)) U (f x) h σ.hom
  have h₂ := stalkPushforward_germ RingCat f (StalkRing.presheaf R) U x h
  have e := congrArg (fun a => a ≫ stalkPushforward RingCat f (StalkRing.presheaf R) x) h₁
  dsimp only at e
  rw [Category.assoc,Category.assoc,h₂] at e
  exact ConcreteCategory.congr_hom e t

theorem scalar_global (z : Coeff S ⊤) :
    scalar σ x (global S (f x) z) = global R x (pull σ ⊤ z) :=
  scalar_germ σ x (show f x ∈ (⊤ : Opens Y) from trivial) z
end Oka.Grauert.Ringed
