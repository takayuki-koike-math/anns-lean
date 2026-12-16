module

public import ANNS.ChapterII.InjectiveHorseshoe
public import ANNS.ChapterII.ProjectResolution
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! # ANNS II.3.47(iii). Three compatible resolutions and their comparison maps -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ANNS.ChapterII

universe u v

namespace Horseshoe

variable {C : Type u} [Category.{v} C] [Abelian C]

local instance : (π₁ : ShortComplex C ⥤ C).Additive := remark_3_39_left _
local instance : (π₂ : ShortComplex C ⥤ C).Additive := remark_3_39_left _
local instance : (π₃ : ShortComplex C ⥤ C).Additive := remark_3_39_left _

variable [EnoughInjectives C] (S : Row C)

abbrev left : InjectiveResolution S.val.X₁ :=
  projectResolution π₁ (resolution S) (term_left S)

abbrev middle : InjectiveResolution S.val.X₂ :=
  projectResolution π₂ (resolution S) (term_middle S)

abbrev right : InjectiveResolution S.val.X₃ :=
  projectResolution π₃ (resolution S) (term_right S)

def first : (left S).cocomplex ⟶ (middle S).cocomplex :=
  (π₁Toπ₂.mapHomologicalComplex _).app (resolution S).cocomplex

def second : (middle S).cocomplex ⟶ (right S).cocomplex :=
  (π₂Toπ₃.mapHomologicalComplex _).app (resolution S).cocomplex

theorem first_augmentation :
    (left S).ι.f 0 ≫ (first S).f 0 = S.val.f ≫ (middle S).ι.f 0 := by
  unfold left middle
  erw [projectResolution_zero, projectResolution_zero]
  exact ((resolution S).ι.f 0).comm₁₂

theorem second_augmentation :
    (middle S).ι.f 0 ≫ (second S).f 0 = S.val.g ≫ (right S).ι.f 0 := by
  unfold middle right
  erw [projectResolution_zero, projectResolution_zero]
  exact ((resolution S).ι.f 0).comm₂₃

def sequence : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (first S) (second S) (by
    apply HomologicalComplex.hom_ext
    exact fun n ↦ (term S n).zero)

variable {S} {T : Row C}

def comparison (φ : S.val ⟶ T.val) : sequence S ⟶ sequence T where
  τ₁ := (π₁.mapHomologicalComplex _).map (InjectiveResolution.desc φ (resolution T) (resolution S))
  τ₂ := (π₂.mapHomologicalComplex _).map (InjectiveResolution.desc φ (resolution T) (resolution S))
  τ₃ := (π₃.mapHomologicalComplex _).map (InjectiveResolution.desc φ (resolution T) (resolution S))
  comm₁₂ := (π₁Toπ₂.mapHomologicalComplex _).naturality _
  comm₂₃ := (π₂Toπ₃.mapHomologicalComplex _).naturality _

theorem comparison_left (φ : S.val ⟶ T.val) :
    (left S).ι.f 0 ≫ (comparison (S := S) (T := T) φ).τ₁.f 0 = φ.τ₁ ≫ (left T).ι.f 0 :=
  projected_comparison π₁ (resolution S) (term_left S) (resolution T) (term_left T) φ

theorem comparison_right (φ : S.val ⟶ T.val) :
    (right S).ι.f 0 ≫ (comparison (S := S) (T := T) φ).τ₃.f 0 = φ.τ₃ ≫ (right T).ι.f 0 :=
  projected_comparison π₃ (resolution S) (term_right S) (resolution T) (term_right T) φ

variable (S)

theorem image_shortExact {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] :
    ((sequence S).map (F.mapHomologicalComplex _)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  obtain ⟨s⟩ := term_split S n
  exact (s.map F).shortExact

end Horseshoe

end ANNS.ChapterII
