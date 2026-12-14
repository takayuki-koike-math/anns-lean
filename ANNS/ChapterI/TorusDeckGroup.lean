module

public import ANNS.ChapterI.TorusLattice

/-! # I.7.7 — actual deck subgroup, translations and winding numbers
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology


def TorusDeck (n : ℕ) : Subgroup ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) where
  carrier := {φ | torusCover n ∘ φ = torusCover n}
  one_mem' := rfl
  mul_mem' := by
    intro f g hf hg
    change torusCover n ∘ f = torusCover n at hf
    change (torusCover n ∘ f) ∘ g = _
    rw [hf]
    exact hg
  inv_mem' := by
    intro f hf
    change torusCover n ∘ f = torusCover n at hf
    change torusCover n ∘ f.symm = torusCover n
    funext x
    exact (congrFun hf (f.symm x)).symm.trans
      (congrArg (torusCover n) (f.apply_symm_apply x))

def deckTranslation (n : ℕ) : Multiplicative (Fin n → ℤ) →* TorusDeck n where
  toFun m := ⟨integerTranslation m.toAdd,integerTranslation_preserves _⟩
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change x + (fun _ ↦ ((0 : ℤ) : ℝ)) = x
    funext i
    simp
  map_mul' m k := Subtype.ext (Homeomorph.ext fun x ↦ integerTranslation_add m.toAdd k.toAdd x)

theorem deck_bijective (n : ℕ) : Bijective (deckTranslation n) := by
  constructor
  · intro m k e
    apply Multiplicative.toAdd.injective
    obtain ⟨z,_,hu⟩ := deckTransformation_eq_translation n
      (integerTranslation m.toAdd) (integerTranslation_preserves _)
    have h : integerTranslation m.toAdd = integerTranslation k.toAdd :=
      congrArg Subtype.val e
    exact (hu _ rfl).trans (hu k.toAdd (congrArg DFunLike.coe h)).symm
  · intro φ
    obtain ⟨m,he,_⟩ := deckTransformation_eq_translation n φ.val φ.property
    exact ⟨Multiplicative.ofAdd m,Subtype.ext (Homeomorph.ext fun x ↦ (congrFun he x).symm)⟩

def deckIso (n : ℕ) : Multiplicative (Fin n → ℤ) ≃* TorusDeck n :=
  MulEquiv.ofBijective (deckTranslation n) (deck_bijective n)

def torusDeckWinding (n : ℕ) : Pi1 (Torus n) (fun _ ↦ 1) ≃* TorusDeck n :=
  (torusWindingIso n).trans (deckIso n)

end ANNS.AlgebraicTopology
