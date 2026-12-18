module

public import Oka.HyperCompositeIso
public import Oka.HyperAdapted

/-! A termwise criterion for composition of bounded-below right derived functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
variable {P : D → Prop}

theorem comparison_of_computes (c : Computes G P)
    (h : ∀ A : C, Injective A → P (F.obj A)) :
    IsIso (comparison F G) := by
  apply comparison_isIso
  intro I j
  exact c.unit G (F.mapCochainComplexPlus.obj I) (fun i => h _ (j i))

def computesIso (c : Computes G P)
    (h : ∀ A : C, Injective A → P (F.obj A)) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  let _ := comparison_of_computes F G c h
  asIso (comparison F G)

instance computesIso_shift (c : Computes G P)
    (h : ∀ A : C, Injective A → P (F.obj A)) :
    (computesIso F G c h).hom.CommShift ℤ :=
  inferInstanceAs ((comparison F G).CommShift ℤ)
end Oka.Grauert.Hyper
