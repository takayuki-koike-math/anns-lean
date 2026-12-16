module

public import ANNS.ChapterII.SimultaneousResolutions
public import ANNS.ChapterII.ExactTransport
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! # ANNS II.3.47–49. The connecting map from the simultaneous resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

namespace Horseshoe

variable (S : Row C) (n : ℕ)

abbrev imageSequence := (sequence S).map (F.mapHomologicalComplex _)

def compareLeft : (F.rightDerived n).obj S.val.X₁ ≅ (imageSequence F S).X₁.homology n :=
  (left S).isoRightDerivedObj F n

def compareMiddle : (F.rightDerived n).obj S.val.X₂ ≅ (imageSequence F S).X₂.homology n :=
  (middle S).isoRightDerivedObj F n

def compareRight : (F.rightDerived n).obj S.val.X₃ ≅ (imageSequence F S).X₃.homology n :=
  (right S).isoRightDerivedObj F n

theorem compare_first :
    (F.rightDerived n).map S.val.f ≫ (compareMiddle F S n).hom =
      (compareLeft F S n).hom ≫ HomologicalComplex.homologyMap (imageSequence F S).f n :=
  definition_3_46_naturality F S.val.f _ _ (first S) (first_augmentation S) n

theorem compare_second :
    (F.rightDerived n).map S.val.g ≫ (compareRight F S n).hom =
      (compareMiddle F S n).hom ≫ HomologicalComplex.homologyMap (imageSequence F S).g n :=
  definition_3_46_naturality F S.val.g _ _ (second S) (second_augmentation S) n

def boundary : (F.rightDerived n).obj S.val.X₃ ⟶ (F.rightDerived (n+1)).obj S.val.X₁ :=
  (compareRight F S n).hom ≫ (image_shortExact S F).δ n (n+1) rfl ≫
    (compareLeft F S (n+1)).inv

theorem compare_boundary :
    boundary F S n ≫ (compareLeft F S (n+1)).hom =
      (compareRight F S n).hom ≫ (image_shortExact S F).δ n (n+1) rfl := by
  simp only [boundary, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem exact_middle :
    ExactPair ((F.rightDerived n).map S.val.f) ((F.rightDerived n).map S.val.g) := by
  refine ExactPair.transport ?_ (compareLeft F S n) (compareMiddle F S n) (compareRight F S n)
    (compare_first F S n) (compare_second F S n)
  exact ⟨_, (image_shortExact S F).homology_exact₂ n⟩

theorem exact_right :
    ExactPair ((F.rightDerived n).map S.val.g) (boundary F S n) := by
  refine ExactPair.transport ?_ (compareMiddle F S n) (compareRight F S n)
    (compareLeft F S (n+1)) (compare_second F S n) (compare_boundary F S n)
  exact ⟨_, (image_shortExact S F).homology_exact₃ n (n+1) rfl⟩

theorem exact_left :
    ExactPair (boundary F S n) ((F.rightDerived (n+1)).map S.val.f) := by
  refine ExactPair.transport ?_ (compareRight F S n) (compareLeft F S (n+1))
    (compareMiddle F S (n+1)) (compare_boundary F S n) (compare_first F S (n+1))
  exact ⟨_, (image_shortExact S F).homology_exact₁ n (n+1) rfl⟩

end Horseshoe

end ANNS.ChapterII
