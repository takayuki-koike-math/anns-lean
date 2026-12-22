module

public import ANNS.ChapterIII.KazamaInverseGenerator

/-! # ANNS III.2.198. Naturality of the Mayer–Vietoris short exact sequence under inverse image -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 689000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.InverseImage

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.Bumping CategoryTheory.Abelian
attribute [local instance] has_ext BaseMap.left BaseMap.right BaseMap.additive
variable {X Y : TopCat.{0}} {B D : Opens Y} {G H : Opens X}
variable {F : AbSheaf X} {T : AbSheaf Y} (f : Y ⟶ X)
variable (i : B ≤ BaseMap.pre f G) (j : D ≤ BaseMap.pre f H)

include i j in
theorem inf_pre : B ⊓ D ≤ BaseMap.pre f (G ⊓ H) := inf_le_inf i j

include i j in
theorem sup_pre : B ⊔ D ≤ BaseMap.pre f (G ⊔ H) := sup_le_sup i j

theorem expand_lift {C : Type*} [Category.{0} C] [Preadditive C]
    {L M N : C} [HasBinaryBiproduct M N] (g : L ⟶ M) (h : L ⟶ N) :
    biprod.lift g h = g ≫ biprod.inl + h ≫ biprod.inr := by
  apply biprod.hom_ext <;> simp [Preadditive.add_comp]

def middle : generator B ⊞ generator D ⟶
    (BaseMap.inv f).obj (generator G ⊞ generator H) :=
  biprod.desc (arrow f i ≫ (BaseMap.inv f).map biprod.inl)
    (arrow f j ≫ (BaseMap.inv f).map biprod.inr)

theorem square_left :
    arrow f (inf_pre f i j) ≫ (BaseMap.inv f).map
      (biprod.lift (Along.change (inf_le_left : G ⊓ H ≤ G))
        (-Along.change (inf_le_right : G ⊓ H ≤ H))) =
    biprod.lift (Along.change (inf_le_left : B ⊓ D ≤ B))
      (-Along.change (inf_le_right : B ⊓ D ≤ D)) ≫ middle f i j := by
  have h := arrow_natural f (inf_pre f i j) i inf_le_left inf_le_left
  have k := arrow_natural f (inf_pre f i j) j inf_le_right inf_le_right
  rw [expand_lift,expand_lift]
  simp only [middle,Functor.map_add,Functor.map_comp,Functor.map_neg,
    Preadditive.add_comp,Preadditive.comp_add,Preadditive.neg_comp,Preadditive.comp_neg,
    Category.assoc,biprod.inl_desc,biprod.inr_desc]
  rw [← Category.assoc,← Category.assoc (arrow _ _) _ _,← h,← k,Category.assoc,Category.assoc]

theorem square_right :
    middle f i j ≫ (BaseMap.inv f).map
      (biprod.desc (Along.change (le_sup_left : G ≤ G ⊔ H))
        (Along.change (le_sup_right : H ≤ G ⊔ H))) =
    biprod.desc (Along.change (le_sup_left : B ≤ B ⊔ D))
      (Along.change (le_sup_right : D ≤ B ⊔ D)) ≫ arrow f (sup_pre f i j) := by
  unfold middle
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc,biprod.inl_desc_assoc,Category.assoc,← Functor.map_comp,
      biprod.inl_desc]
    exact (arrow_natural f i (sup_pre f i j) le_sup_left le_sup_left).symm
  rw [biprod.inr_desc_assoc,biprod.inr_desc_assoc,Category.assoc,← Functor.map_comp,
    biprod.inr_desc]
  exact (arrow_natural f j (sup_pre f i j) le_sup_right le_sup_right).symm

def inverseSquare :
    (Opens.mayerVietorisSquare B D).shortComplex ⟶
      (Opens.mayerVietorisSquare G H).shortComplex.map (BaseMap.inv f) where
  τ₁ := arrow f (inf_pre f i j)
  τ₂ := middle f i j
  τ₃ := arrow f (sup_pre f i j)
  comm₁₂ := square_left f i j
  comm₂₃ := square_right f i j

end ANNS.ChapterIII.Kazama.InverseImage
