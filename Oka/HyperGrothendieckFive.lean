module

public import Oka.HyperFiveTransport
public import Oka.HyperGrothendieck

/-! Transgression and the low-degree exact sequence of a composite, expressed through ordinary right derived functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
variable (K : DerivedCategory.Plus C) (A : C)
variable (eF : F.rightDerived 0 ≅ F) (eG : G.rightDerived 0 ≅ G)

def horizontal (p : ℕ) :
    ((grothendieck F G A).page 2).X (p,0) ≅ (G.rightDerived p).obj (F.obj A) :=
  grothendieckTerm F G A p 0 ≪≫ (G.rightDerived p).mapIso (eF.app A)

def vertical (q : ℕ) :
    ((grothendieck F G A).page 2).X (0,q) ≅ G.obj ((F.rightDerived q).obj A) :=
  grothendieckTerm F G A 0 q ≪≫ eG.app _

def transgression : G.obj ((F.rightDerived 1).obj A) ⟶ (G.rightDerived 2).obj (F.obj A) :=
  (vertical F G A eG 1).inv ≫ Pages.outgoing (grothendieck F G A) 2 le_rfl 0 1 ≫
    (horizontal F G A eF 2).hom

def grothendieckFive (e : (F ⋙ G).rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) :
    FiveTerms ((G.rightDerived 1).obj (F.obj A)) (((F ⋙ G).rightDerived 1).obj A)
      (G.obj ((F.rightDerived 1).obj A)) ((G.rightDerived 2).obj (F.obj A))
      (((F ⋙ G).rightDerived 2).obj A) (transgression F G A eF eG) :=
  (Pages.five (grothendieckLimit F G A e 1) (grothendieckLimit F G A e 2)
    (first_quadrant F G A 2 (-2) 2 le_rfl (by decide))
    (first_quadrant F G A 2 4 (-1) le_rfl (by decide))).transport
      (horizontal F G A eF 1) (Iso.refl _) (vertical F G A eG 1)
      (horizontal F G A eF 2) (Iso.refl _)
end Oka.Grauert.Hyper
