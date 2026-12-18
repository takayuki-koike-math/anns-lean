module

public import Oka.RegularAction

/-! The local homomorphism induced by the analytic map, with its action on local sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

open TopCat.Presheaf
variable (x : X)

def pullAt : stalk S (f x) →+* stalk R x :=
  ((stalkFunctor RingCat (f x)).map u.σ.hom ≫
    stalkPushforward RingCat f (StalkRing.presheaf R) x).hom

theorem pullAt_germ {U : Opens Y} (h : f x ∈ U) (t : Coeff S U) :
    pullAt u x (StalkRing.germ S h t) =
      StalkRing.germ R (show x ∈ pre f U from h) (pull u.σ U t) := by
  have h₁ := stalkFunctor_map_germ (F := StalkRing.presheaf S)
    (G := (pushforward RingCat f).obj (StalkRing.presheaf R)) U (f x) h u.σ.hom
  have h₂ := stalkPushforward_germ RingCat f (StalkRing.presheaf R) U x h
  have e := congrArg (fun a => a ≫ stalkPushforward RingCat f (StalkRing.presheaf R) x) h₁
  dsimp only at e
  rw [Category.assoc,Category.assoc,h₂] at e
  exact ConcreteCategory.congr_hom e t

theorem pullAt_global (z : Coeff S ⊤) :
    pullAt u x (global S (f x) z) = global R x (pull u.σ ⊤ z) :=
  pullAt_germ u x (show f x ∈ (⊤ : Opens Y) from trivial) z
theorem eval_pullAt (v : stalk S (f x)) :
    StalkRing.eval T x (pullAt u x v) = StalkRing.eval D (f x) v := by
  obtain ⟨U,_,h,z,rfl⟩ := StalkRing.repr v (show f x ∈ (⊤ : Opens Y) from trivial)
  rw [pullAt_germ,eval_germ,eval_germ,u.square]
  exact g.ev _ _

theorem local_pullAt :
    Ideal.comap (pullAt u x) (maximal T x) = maximal D (f x) := by
  ext v
  rw [Ideal.mem_comap,mem_maximal,mem_maximal,eval_pullAt]
end Oka.Grauert.RegularSequence
