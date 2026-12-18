module

public import Oka.HyperEdgeTwice
public import Oka.HyperPostExt
public import Oka.HyperAdjointEdge

/-! Transitivity of the edge on arbitrary derived objects and its formulation for composable morphisms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 100000
universe v u v' u' w w' u₁ v₁ w₁
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable {S T : ShortComplex C}
variable {E : Type u₁} [Category.{v₁} E] [Abelian E]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w₁} E]
variable [EnoughInjectives C] [EnoughInjectives D]
open DerivedCategory
variable (n : ℤ)

def edges :
    derivedH (F ⋙ G) n ⟶ Plus.homologyFunctor C n ⋙ (F ⋙ G) :=
  Functor.whiskerRight (Hyper.comparison F G) (Plus.homologyFunctor E n) ≫
    Functor.whiskerLeft F.rightDerivedFunctorPlus (edge G n) ≫
    Functor.whiskerRight (edge F n) G

theorem edge_eq : edge (F ⋙ G) n = edges F G n :=
  post_ext (F ⋙ G) (Plus.homologyFunctor E n) (edge_twice F G n)

theorem edge_comp (A : Plus C) :
    (edge (F ⋙ G) n).app A =
      (Plus.homologyFunctor E n).map ((Hyper.comparison F G).app A) ≫
        (edge G n).app (F.rightDerivedFunctorPlus.obj A) ≫
          G.map ((edge F n).app A) :=
  congrArg (fun v => v.app A) (edge_eq F G n)

theorem over_comp {A : Plus C} {B : Plus D} {U : Plus E}
    (v : U ⟶ G.rightDerivedFunctorPlus.obj B) (w : B ⟶ F.rightDerivedFunctorPlus.obj A)
    (u : U ⟶ (F ⋙ G).rightDerivedFunctorPlus.obj A)
    (h : u ≫ (Hyper.comparison F G).app A = v ≫ G.rightDerivedFunctorPlus.map w) :
    over (F ⋙ G) u n = over G v n ≫ G.map (over F w n) := by
  unfold over
  rw [edge_comp,← CategoryTheory.Functor.map_comp_assoc,h,CategoryTheory.Functor.map_comp,
    assoc,assoc]
  erw [edge_natural_assoc G n w,G.map_comp]
end Oka.Grauert.Hyper.Exchange
