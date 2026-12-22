module

public import ANNS.ChapterII.RingedAdjunction

/-! # ANNS IV.2.16. Isomorphisms under a natural comparison of represented functors -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory

namespace Compare
universe u v
variable {C : Type u} [Category.{v} C] {A B : C}
    (e : ∀ Z : C, (A ⟶ Z) ≃ (B ⟶ Z))
    (nat : ∀ {X Y : C} (f : A ⟶ X) (g : X ⟶ Y), e Y (f ≫ g) = e X f ≫ g)

def iso : B ≅ A where
  hom := e A (𝟙 A)
  inv := (e B).symm (𝟙 B)
  hom_inv_id := by rw [← nat,Category.id_comp,Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (e A).injective
    rw [nat,Equiv.apply_symm_apply,Category.id_comp]

include nat

theorem iso_hom {Z : C} (f : A ⟶ Z) :
    (iso e nat).hom ≫ f = e Z f := (nat (𝟙 A) f).symm.trans (by rw [Category.id_comp])

theorem iso_iff {Z : C} (f : A ⟶ Z) :
    IsIso (e Z f) ↔ IsIso f := by
  rw [← iso_hom e nat]
  exact isIso_comp_left_iff _ _

end Compare

end ANNS.ChapterIV.SteinLimit
