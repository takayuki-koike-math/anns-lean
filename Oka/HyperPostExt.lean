module

public import Oka.HyperAbsoluteUnit

/-! Extensionality for a natural transformation out of a derived functor followed by any functor, tested at the derived unit. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 65000
universe v u v' u' w w' v'' u''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {E : Type u''} [Category.{v''} E]
open DerivedCategory
variable (G : Plus D ⥤ E)

theorem post_ext {H : Plus C ⥤ E} {u v : F.rightDerivedFunctorPlus ⋙ G ⟶ H}
    (e : ∀ K : CochainComplex.Plus C,
      G.map (F.rightDerivedFunctorPlusUnit.app K) ≫ u.app (Plus.Q.obj K) =
        G.map (F.rightDerivedFunctorPlusUnit.app K) ≫ v.app (Plus.Q.obj K)) :
    u = v := by
  let _ := derived_post F G
  apply Functor.rightDerived_ext _ (postUnit F G) (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  exact e K
end Oka.Grauert.Hyper.Exchange
