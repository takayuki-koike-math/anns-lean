module

public import Oka.HyperExchangeIso

/-! Pasting of two ordinary functor squares on the individual terms induces pasting on bounded-below complexes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 86000
universe v u v' u' v₁ u₁ v₂ u₂ w w' w₁ w₂ v₃ u₃ v₄ u₄ w₃ w₄
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {S : Type u₁} [Category.{v₁} S] [Abelian S]
variable {T : Type u₂} [Category.{v₂} T] [Abelian T]
variable {J : S ⥤ T} {F : T ⥤ D} {G : S ⥤ C} {P : C ⥤ D}
variable [J.Additive] [F.Additive] [G.Additive] [P.Additive]
open DerivedCategory
variable (z : J ⋙ F ≅ G ⋙ P)
variable {A : Type u₃} [Category.{v₃} A] [Abelian A]
variable {B : Type u₄} [Category.{v₄} B] [Abelian B]
variable {L : A ⥤ S} {H : A ⥤ B} {R : B ⥤ C}
variable [L.Additive] [H.Additive] [R.Additive]
variable (w : L ⋙ G ≅ H ⋙ R) (r : (L ⋙ J) ⋙ F ≅ H ⋙ (R ⋙ P))
variable [HasDerivedCategory.{w'} D]

def Pastes : Prop :=
  ∀ X : A, r.hom.app X = z.hom.app (L.obj X) ≫ P.map (w.hom.app X)

omit [HasDerivedCategory D] in
theorem Pastes.onComplex (e : Pastes z w r) (K : CochainComplex.Plus A) :
    r.hom.mapCochainComplexPlus.app K =
      z.hom.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K) ≫
        P.mapCochainComplexPlus.map (w.hom.mapCochainComplexPlus.app K) := by
  apply ObjectProperty.hom_ext
  ext n : 1
  exact e (K.obj.X n)

theorem Pastes.onDerived (e : Pastes z w r) (K : CochainComplex.Plus A) :
    Plus.Q.map (r.hom.mapCochainComplexPlus.app K) =
      Plus.Q.map (z.hom.mapCochainComplexPlus.app (L.mapCochainComplexPlus.obj K)) ≫
        Plus.Q.map (P.mapCochainComplexPlus.map (w.hom.mapCochainComplexPlus.app K)) := by
  rw [Pastes.onComplex z w r e,CategoryTheory.Functor.map_comp]
end Oka.Grauert.Hyper.Exchange
