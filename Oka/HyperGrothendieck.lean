module

public import Oka.HyperSpectralRange
public import Oka.HyperCompositeCriterion

/-! The Grothendieck spectral sequence for a composition, on complexes and on ordinary objects. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 131000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
variable (K : DerivedCategory.Plus C) (A : C)

abbrev compositeSequence : E₂CohomologicalSpectralSequence E :=
  sequence G (F.rightDerivedFunctorPlus.obj K)

def compositeTerm (p : ℕ) (q : ℤ) :
    ((compositeSequence F G K).page 2).X (p,q) ≅
      (G.rightDerived p).obj ((derivedH F q).obj K) :=
  pageTwo G _ p q

def compositeLimit (e : (F ⋙ G).rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) (a : ℤ) [K.IsGE a] (n : ℤ) :
    Convergence (compositeSequence F G K) a n ((derivedH (F ⋙ G) n).obj K) :=
  let _ := lower_bound F K a
  (convergence G (F.rightDerivedFunctorPlus.obj K) a n).changeTarget
    ((DerivedCategory.Plus.homologyFunctor E n).mapIso (e.symm.app K))

abbrev grothendieck := compositeSequence F G ((DerivedCategory.Plus.singleFunctor C 0).obj A)

def grothendieckTerm (p q : ℕ) :
    ((grothendieck F G A).page 2).X (p,q) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj A) :=
  compositeTerm F G _ p q ≪≫ (G.rightDerived p).mapIso (singleIso F A q)

theorem first_quadrant (r p q : ℤ) (hr : 2 ≤ r) (h : p < 0 ∨ q < 0) :
    IsZero (((grothendieck F G A).page r hr).X (p,q)) :=
  let _ := lower_bound F ((DerivedCategory.Plus.singleFunctor C 0).obj A) 0
  spectral_bounds G _ 0 r p q hr h

def grothendieckLimit (e : (F ⋙ G).rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) (n : ℕ) :
    Convergence (grothendieck F G A) 0 n (((F ⋙ G).rightDerived n).obj A) :=
  (compositeLimit F G ((DerivedCategory.Plus.singleFunctor C 0).obj A) e 0 n).changeTarget (singleIso (F ⋙ G) A n)

def grothendieckOfComputes {P : D → Prop} (c : Computes G P)
    (h : ∀ A : C, Injective A → P (F.obj A)) (n : ℕ) :
    Convergence (grothendieck F G A) 0 n (((F ⋙ G).rightDerived n).obj A) :=
  grothendieckLimit F G A (computesIso F G c h) n
end Oka.Grauert.Hyper
