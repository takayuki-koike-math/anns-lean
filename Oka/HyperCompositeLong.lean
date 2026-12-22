module

public import Oka.HyperTwoRows
public import Oka.HyperGrothendieckFive

/-! The full transgression sequence when the inner functor has no higher terms beyond degree one. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows Oka.Grauert.Hyper
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
universe v u v' u' v'' u'' w w' w''
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasDerivedCategory.{w''} E]
variable [EnoughInjectives C] [EnoughInjectives D]
variable (A : C)
variable (eF : F.rightDerived 0 ≅ F)

theorem only_rows (h : ∀ j : ℕ, 1 < j → IsZero ((F.rightDerived j).obj A)) (i j : ℤ)
    (v : j < 0 ∨ 1 < j) : IsZero (((grothendieck F G A).page 2).X (i,j)) := by
  by_cases e : i < 0 ∨ j < 0
  · exact first_quadrant F G A _ i j le_rfl e
  obtain ⟨i,rfl⟩ : ∃ p : ℕ, i = (p : ℤ) := ⟨i.toNat,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ p : ℕ, j = (p : ℤ) := ⟨j.toNat,by omega⟩
  let _ := Horseshoe.derived_additive G i
  exact ((G.rightDerived i).map_isZero (h j (by omega))).of_iso (grothendieckTerm F G A i j)

def crossMap (p : ℕ) :
    (G.rightDerived p).obj ((F.rightDerived 1).obj A) ⟶
      (G.rightDerived (p+1+1)).obj (F.obj A) :=
  (grothendieckTerm F G A p 1).inv ≫ Pages.cross (grothendieck F G A) p ≫
    (horizontal F G A eF (p+1+1)).hom

def compositeLong (e : (F ⋙ G).rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) (h : ∀ j : ℕ, 1 < j → IsZero ((F.rightDerived j).obj A)) :
    LongSequence (fun p => (G.rightDerived (p+1)).obj (F.obj A))
      (fun p => ((F ⋙ G).rightDerived (p+1)).obj A)
      (fun p => (G.rightDerived p).obj ((F.rightDerived 1).obj A)) (crossMap F G A eF) :=
  (Pages.twoRows (only_rows F G A h)
    (B := fun p => ((F ⋙ G).rightDerived (p+1)).obj A)
    (fun p => grothendieckLimit F G A e (p+1))).transport
      (fun p => horizontal F G A eF (p+1)) (fun _ => Iso.refl _)
      (fun p => grothendieckTerm F G A p 1)
end Oka.Grauert.Hyper
