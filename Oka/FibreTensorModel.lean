module

public import Oka.AbPointCopies
public import Oka.FiniteLayerRows

/-! Recognizing tensor coefficients at stalks and in cohomology via additive equivalences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint
variable {Z : Type} [TopologicalSpace Z] {F G L : AbSheaf Z}
variable {R : Type} [CommRing R] {E E' : Type}
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable {q : ℕ} {P : AbSheaf Z ⥤ AddCommGrpCat.{0}}
open scoped TensorProduct

/-- A module description of the value of an additive functor. -/
structure Model (R : Type) [CommRing R] (P : AbSheaf Z ⥤ AddCommGrpCat.{0}) (F : AbSheaf Z) where
  A : ModuleCat.{0} R
  e : A ≃+ P.obj F

/-- Local action on the sheaf, with its given descriptions at stalks and in degree q. -/
structure Action (R : Type) [CommRing R] (F : AbSheaf Z) (q : ℕ) where
  scalar : R → (F ⟶ F)
  stalk : ∀ x : Z, Model R (functor x) F
  coh : Model R (cohomology Z q) F
  at_point : ∀ (x : Z) (r : R) (z : (stalk x).A),
    AbPoint.map x (scalar r) ((stalk x).e z) = (stalk x).e (r • z)
  on_coh : ∀ (r : R) (z : coh.A),
    Sheaf.H.map (scalar r) q (coh.e z) = coh.e (r • z)

def Realizes (B : Model R P F) (u : E → (F ⟶ G)) : Prop :=
  ∃ e : (E ⊗[R] B.A) ≃+ P.obj G, ∀ y z, e (y ⊗ₜ[R] z) = AbPoint.apply P (u y) (B.e z)

def QuotientAt (B : Model R P F) (I : Ideal R) (a : F ⟶ G) : Prop :=
  Function.Surjective (AbPoint.apply P a) ∧
    ∀ z, AbPoint.apply P a (B.e z) = 0 ↔ z ∈ I • (⊤ : Submodule R B.A)

def Stalks (D : Action R F q) (u : E → (F ⟶ G)) : Prop :=
  ∀ x : Z, Realizes (D.stalk x) u

def Reduction (D : Action R F q) (I : Ideal R) (a : F ⟶ G) : Prop :=
  ∀ x : Z, QuotientAt (D.stalk x) I a

def Flat (D : Action R F q) : Prop := ∀ x : Z, Module.Flat R (D.stalk x).A
end Oka.Grauert.FibreTensor
