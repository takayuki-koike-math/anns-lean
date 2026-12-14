module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# ANNS Mini-Exercise II.3.26

The actual cones/cocones and their universal maps follow Appendix pp. 873--875.
For part (iii), a greatest element suffices; directedness is unnecessary once that
element exists. All categories and functors are mathlib's original structures.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace ANNS.ChapterII

universe u v uI vI

variable {I : Type uI} [Category.{vI} I] {C : Type u} [Category.{v} C]

/-- II.3.26(i), including existence of the prescribed limit cone. -/
def mini_exercise_3_26_i {i₀ : I} (h : IsInitial i₀) (F : I ⥤ C) :
    IsLimit (coneOfDiagramInitial h F) := limitOfDiagramInitial h F

theorem mini_exercise_3_26_i_projection {i₀ : I} (h : IsInitial i₀)
    (F : I ⥤ C) (i : I) :
    (coneOfDiagramInitial h F).π.app i = F.map (h.to i) := rfl

/-- The universal map is precisely the component at the initial object. -/
theorem mini_exercise_3_26_i_lift {i₀ : I} (h : IsInitial i₀)
    (F : I ⥤ C) (s : Cone F) :
    (mini_exercise_3_26_i h F).lift s = s.π.app i₀ := rfl

theorem mini_exercise_3_26_i_hasLimit {i₀ : I} (h : IsInitial i₀) (F : I ⥤ C) :
    HasLimit F := HasLimit.mk ⟨_, mini_exercise_3_26_i h F⟩

noncomputable def mini_exercise_3_26_i_iso {i₀ : I} (h : IsInitial i₀)
    (F : I ⥤ C) [HasLimit F] : limit F ≅ F.obj i₀ :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit F) (mini_exercise_3_26_i h F)

/-- II.3.26(ii), with the prescribed cocone rather than an arbitrary colimit. -/
def mini_exercise_3_26_ii {i₁ : I} (h : IsTerminal i₁) (F : I ⥤ C) :
    IsColimit (coconeOfDiagramTerminal h F) := colimitOfDiagramTerminal h F

theorem mini_exercise_3_26_ii_inclusion {i₁ : I} (h : IsTerminal i₁)
    (F : I ⥤ C) (i : I) :
    (coconeOfDiagramTerminal h F).ι.app i = F.map (h.from i) := rfl

/-- The universal map is precisely the component at the terminal object. -/
theorem mini_exercise_3_26_ii_desc {i₁ : I} (h : IsTerminal i₁)
    (F : I ⥤ C) (s : Cocone F) :
    (mini_exercise_3_26_ii h F).desc s = s.ι.app i₁ := rfl

theorem mini_exercise_3_26_ii_hasColimit {i₁ : I} (h : IsTerminal i₁) (F : I ⥤ C) :
    HasColimit F := HasColimit.mk ⟨_, mini_exercise_3_26_ii h F⟩

noncomputable def mini_exercise_3_26_ii_iso {i₁ : I} (h : IsTerminal i₁)
    (F : I ⥤ C) [HasColimit F] : colimit F ≅ F.obj i₁ :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit F) (mini_exercise_3_26_ii h F)

section GreatestElement

variable {J : Type uI} [Preorder J] {m : J}

/-- The greatest element is terminal in the actual preorder category. -/
def greatestElementTerminal (hm : ∀ j, j ≤ m) : IsTerminal m :=
  IsTerminal.ofUniqueHom (fun j => homOfLE (hm j)) (fun _ _ => Subsingleton.elim _ _)

/-- II.3.26(iii), inductive systems with a greatest index. -/
def mini_exercise_3_26_iii_colimit (hm : ∀ j, j ≤ m) (F : J ⥤ C) :
    IsColimit (coconeOfDiagramTerminal (greatestElementTerminal hm) F) :=
  mini_exercise_3_26_ii (greatestElementTerminal hm) F

/-- II.3.26(iii), projective systems with a greatest index. -/
def mini_exercise_3_26_iii_limit (hm : ∀ j, j ≤ m) (G : Jᵒᵖ ⥤ C) :
    IsLimit (coneOfDiagramInitial (initialOpOfTerminal (greatestElementTerminal hm)) G) :=
  mini_exercise_3_26_i (initialOpOfTerminal (greatestElementTerminal hm)) G

noncomputable def mini_exercise_3_26_iii_colimit_iso (hm : ∀ j, j ≤ m)
    (F : J ⥤ C) [HasColimit F] : colimit F ≅ F.obj m :=
  mini_exercise_3_26_ii_iso (greatestElementTerminal hm) F

noncomputable def mini_exercise_3_26_iii_limit_iso (hm : ∀ j, j ≤ m)
    (G : Jᵒᵖ ⥤ C) [HasLimit G] : limit G ≅ G.obj (op m) :=
  mini_exercise_3_26_i_iso (initialOpOfTerminal (greatestElementTerminal hm)) G

end GreatestElement

end ANNS.ChapterII
