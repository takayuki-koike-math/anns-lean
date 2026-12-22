module

public import ANNS.ChapterIII.BumpObstruction

/-! # ANNS III.2.199. A morphism between the short exact sequences of free sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 490000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterIII.Bumping CategoryTheory.Abelian
attribute [local instance] has_ext

variable {Y : TopCat.{0}} {B D G H : Opens Y}
variable (i : B ≤ G) (j : D ≤ H)

theorem change_comp {T : Opens Y} (k : G ≤ T) :
    Along.change i ≫ Along.change k = Along.change (i.trans k) := by
  unfold Along.change
  rw [← Functor.map_comp,← yoneda.map_comp]
  rfl

theorem square_left :
    biprod.lift (Along.change (inf_le_left : B ⊓ D ≤ B))
      (-Along.change (inf_le_right : B ⊓ D ≤ D)) ≫
      biprod.map (Along.change i) (Along.change j) =
    Along.change (inf_le_inf i j) ≫ biprod.lift
      (Along.change (inf_le_left : G ⊓ H ≤ G)) (-Along.change (inf_le_right : G ⊓ H ≤ H)) := by
  apply biprod.hom_ext
  · simp only [Category.assoc,biprod.map_fst,biprod.lift_fst_assoc,biprod.lift_fst,change_comp]
  simp only [Category.assoc,biprod.map_snd,biprod.lift_snd_assoc,biprod.lift_snd,
    Preadditive.neg_comp,Preadditive.comp_neg,change_comp]

theorem square_right :
    biprod.desc (Along.change (le_sup_left : B ≤ B ⊔ D))
      (Along.change (le_sup_right : D ≤ B ⊔ D)) ≫ Along.change (sup_le_sup i j) =
    biprod.map (Along.change i) (Along.change j) ≫ biprod.desc
      (Along.change (le_sup_left : G ≤ G ⊔ H)) (Along.change (le_sup_right : H ≤ G ⊔ H)) := by
  apply biprod.hom_ext'
  · simp only [biprod.inl_desc_assoc,biprod.inl_map_assoc,biprod.inl_desc,change_comp]
  simp only [biprod.inr_desc_assoc,biprod.inr_map_assoc,biprod.inr_desc,change_comp]

def squareMap :
    (Opens.mayerVietorisSquare B D).shortComplex ⟶
      (Opens.mayerVietorisSquare G H).shortComplex where
  τ₁ := Along.change (inf_le_inf i j)
  τ₂ := biprod.map (Along.change i) (Along.change j)
  τ₃ := Along.change (sup_le_sup i j)
  comm₁₂ := (square_left i j).symm
  comm₂₃ := (square_right i j).symm

end ANNS.ChapterIII.Kazama.Suspension
