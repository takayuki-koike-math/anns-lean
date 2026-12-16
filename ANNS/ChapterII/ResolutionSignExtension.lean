module

public import ANNS.ChapterII.ResolutionSignLift

/-! # ANNS II.3.49 and A.1.5. Lifting along a simultaneous injective resolution. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionSign

universe u v w z

open HomologicalComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    {I J K L : CochainComplex C ℕ} {i : ℕ}

open Horseshoe ResolutionCycles
variable [EnoughInjectives C] (S : Row C)

def retraction (n : ℕ) : (middle S).cocomplex.X n ⟶ (left S).cocomplex.X n :=
  (term_split S n).some.r

def sectionMap (n : ℕ) : (right S).cocomplex.X n ⟶ (middle S).cocomplex.X n :=
  (term_split S n).some.s

@[reassoc] theorem first_retraction (n : ℕ) :
    (first S).f n ≫ retraction S n = 𝟙 _ := (term_split S n).some.f_r

@[reassoc] theorem section_second (n : ℕ) :
    sectionMap S n ≫ (second S).f n = 𝟙 _ := (term_split S n).some.s_g

theorem splitting (n : ℕ) :
    retraction S n ≫ (first S).f n + (second S).f n ≫ sectionMap S n = 𝟙 _ :=
  (term_split S n).some.id

@[reassoc] theorem first_second (n : ℕ) :
    (first S).f n ≫ (second S).f n = 0 := (term S n).zero

theorem second_epi (n : ℕ) : Epi ((second S).f n) := (term_split S n).some.shortExact.epi_g

variable {S} (b : Lift (left S).cocomplex K i) (t : S.val.X₂ ⟶ K.X i)

/-- A lift from the left column extended to each term of the middle column.
No commutation with the differential is imposed on this extension. -/
structure Extension where
  u : ∀ (n j : ℕ), i+n=j → ((middle S).cocomplex.X n ⟶ K.X j)
  restrict : ∀ (n j : ℕ) (e : i+n=j), (first S).f n ≫ u n j e = b.f n j e
  start : (middle S).ι.f 0 ≫ u 0 i rfl = t

theorem extend_zero [Injective (K.X i)]
    (hb : (left S).ι.f 0 ≫ b.f 0 i rfl = S.val.f ≫ t) :
    ∃ u : (middle S).cocomplex.X 0 ⟶ K.X i,
      (first S).f 0 ≫ u = b.f 0 i rfl ∧ (middle S).ι.f 0 ≫ u = t := by
  have := S.property.epi_g
  let w := retraction S 0 ≫ b.f 0 i rfl
  have hw : (first S).f 0 ≫ w = b.f 0 i rfl := by
    unfold w
    rw [first_retraction_assoc]
  have hz : S.val.f ≫ ((show S.val.X₂ ⟶ K.X i from (middle S).ι.f 0 ≫ w) - t) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, ← first_augmentation, Category.assoc, hw,
      hb, sub_self]
  let p := S.property.exact.desc _ hz
  let P := Injective.factorThru p ((right S).ι.f 0)
  refine ⟨w - (second S).f 0 ≫ P, ?_, ?_⟩
  · rw [Preadditive.comp_sub, hw, first_second_assoc, zero_comp, sub_zero]
  · rw [Preadditive.comp_sub, ← Category.assoc _ ((second S).f 0), second_augmentation, Category.assoc,
      show (right S).ι.f 0 ≫ P = p from Injective.comp_factorThru _ _,
      show S.val.g ≫ p = _ from S.property.exact.g_desc _ hz, sub_sub_cancel]

def extend [Injective (K.X i)]
    (hb : (left S).ι.f 0 ≫ b.f 0 i rfl = S.val.f ≫ t) :
    Extension b t where
  u n j e := by
    cases n with
    | zero => subst j; exact (extend_zero b t hb).choose
    | succ n => exact retraction S _ ≫ b.f _ j e
  restrict n j e := by
    cases n with
    | zero => subst j; exact (extend_zero b t hb).choose_spec.1
    | succ n => exact first_retraction_assoc _ _ _
  start := (extend_zero b t hb).choose_spec.2

end ANNS.ChapterII.ResolutionSign
