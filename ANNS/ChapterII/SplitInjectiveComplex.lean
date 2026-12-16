module

public import ANNS.ChapterII.DerivedFunctorBasics
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-! # ANNS II.3.47(iii). Injectives in the category of short complexes -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ANNS.ChapterII

universe u v

namespace Horseshoe

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A map into the standard split sequence is determined by the projection
from the middle term and the map from the third term. -/
def intoSplit {X Y : C} {S : ShortComplex C} (a : S.X₂ ⟶ X) (b : S.X₃ ⟶ Y) :
    S ⟶ standardSplit X Y where
  τ₁ := S.f ≫ a
  τ₂ := biprod.lift a (S.g ≫ b)
  τ₃ := b
  comm₁₂ := by
    change _ ≫ (biprod.inl : X ⟶ X ⊞ Y) = _
    apply biprod.hom_ext <;> simp
  comm₂₃ := by exact biprod.lift_snd _ _

theorem intoSplit_ext {X Y : C} {S : ShortComplex C} (f g : S ⟶ standardSplit X Y)
    (h : f.τ₂ ≫ (biprod.fst : X ⊞ Y ⟶ X) = g.τ₂ ≫ biprod.fst) (k : f.τ₃ = g.τ₃) :
    f = g := by
  have h₂ : f.τ₂ = g.τ₂ := biprod.hom_ext _ _ h
    (f.comm₂₃.trans ((congrArg (S.g ≫ ·) k).trans g.comm₂₃.symm))
  refine ShortComplex.hom_ext _ _ ?_ h₂ k
  have : Mono (standardSplit X Y).f := (standardSplit_shortExact X Y).mono_f
  rw [← cancel_mono (standardSplit X Y).f,f.comm₁₂,g.comm₁₂,h₂]

theorem split_injective (X Y : C) [Injective X] [Injective Y] :
    Injective (standardSplit X Y) where
  factors {S T} f i _ := by
    have hi₂ : Mono i.τ₂ := inferInstanceAs (Mono (π₂.map i))
    have hi₃ : Mono i.τ₃ := inferInstanceAs (Mono (π₃.map i))
    let a := Injective.factorThru (f.τ₂ ≫ (biprod.fst : X ⊞ Y ⟶ X)) i.τ₂
    let b := Injective.factorThru (show S.X₃ ⟶ Y from f.τ₃) i.τ₃
    refine ⟨intoSplit a b, intoSplit_ext _ _ ?_ ?_⟩
    · change (i.τ₂ ≫ biprod.lift a (T.g ≫ b)) ≫ biprod.fst = _
      rw [Category.assoc, biprod.lift_fst]
      exact Injective.comp_factorThru _ _
    · exact Injective.comp_factorThru _ _

theorem mono_components {S T : ShortComplex C} (f : S ⟶ T)
    (h₁ : Mono f.τ₁) (h₂ : Mono f.τ₂) (h₃ : Mono f.τ₃) : Mono f where
  right_cancellation g h e := by
    apply ShortComplex.hom_ext
    · exact (cancel_mono f.τ₁).mp (congrArg (fun q ↦ q.τ₁) e)
    · exact (cancel_mono f.τ₂).mp (congrArg (fun q ↦ q.τ₂) e)
    · exact (cancel_mono f.τ₃).mp (congrArg (fun q ↦ q.τ₃) e)

end Horseshoe

end ANNS.ChapterII
