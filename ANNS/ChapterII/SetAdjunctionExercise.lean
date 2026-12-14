module

public import ANNS.ChapterII.AdjunctionLimits
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Tactic

/-! # ANNS Mini-Exercise II.3.37, following Appendix pp. 876--877

The actual powerset functors satisfy image ⊣ preimage ⊣ universal image.
The three valid identities hold even for empty index types. A two-point to
one-point map gives exactly the Appendix's failed intersection identity.
-/

@[expose] public section
noncomputable section
open CategoryTheory Set

namespace ANNS.ChapterII

variable {X Y Λ : Type*} (f : X → Y)

def directImageFunctor : Set X ⥤ Set Y := (Set.image_preimage (f := f)).monotone_l.functor

def inverseImageFunctor : Set Y ⥤ Set X := (Set.image_preimage (f := f)).monotone_u.functor

def universalImageFunctor : Set X ⥤ Set Y := (Set.preimage_kernImage (f := f)).monotone_u.functor

def imagePreimageAdjunction : directImageFunctor f ⊣ inverseImageFunctor f :=
  (Set.image_preimage (f := f)).adjunction

def preimageUniversalAdjunction : inverseImageFunctor f ⊣ universalImageFunctor f :=
  (Set.preimage_kernImage (f := f)).adjunction

theorem directImageFunctor_obj (A : Set X) : (directImageFunctor f).obj A=f '' A := rfl

theorem inverseImageFunctor_obj (B : Set Y) : (inverseImageFunctor f).obj B=f ⁻¹' B := rfl

theorem universalImageFunctor_obj (A : Set X) (y : Y) :
    y ∈ (universalImageFunctor f).obj A ↔ f ⁻¹' {y} ⊆ A := Iff.rfl

theorem mini_exercise_3_37_i (A : Λ → Set X) : f '' (⋃ i, A i) = ⋃ i, f '' A i :=
  Set.image_iUnion

theorem mini_exercise_3_37_iii (B : Λ → Set Y) : f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i :=
  Set.preimage_iUnion

theorem mini_exercise_3_37_iv (B : Λ → Set Y) : f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i :=
  Set.preimage_iInter

theorem mini_exercise_3_37_ii_counterexample :
    (fun _ : Bool ↦ ()) '' (⋂ b : Bool, ({b} : Set Bool)) ≠
      ⋂ b : Bool, (fun _ : Bool ↦ ()) '' ({b} : Set Bool) := by
  have h : (⋂ b : Bool, ({b} : Set Bool))=∅ := by
    ext x
    simp only [mem_iInter, mem_singleton_iff, mem_empty_iff_false, iff_false]
    intro hx
    have hfalse := hx false
    have htrue := hx true
    cases x <;> simp_all
  simp [h]

end ANNS.ChapterII
