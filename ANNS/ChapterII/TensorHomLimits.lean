module

public import ANNS.ChapterII.AdjunctionLimits
public import ANNS.ChapterII.ExactnessCriteria
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # ANNS II.3.41. Tensor on the right and the internal Hom -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

open scoped MonoidalCategory

namespace ANNS.ChapterII

universe u

variable {R : Type u} [CommRing R] (N : ModuleCat.{u} R)
    {I : Type u} [SmallCategory I]

/-- Use the braiding to put N on the side used in equation (83). -/
def example_3_41_adj : tensorRight N ⊣ ihom N :=
  (ihom.adjunction N).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight N)

theorem example_3_41_exact :
    RightExact (tensorRight N) ∧ LeftExact (ihom N) := by
  have := (example_3_41_adj N).leftAdjoint_preservesColimits
  have := (example_3_41_adj N).rightAdjoint_preservesLimits
  exact ⟨inferInstance,inferInstance⟩

def example_3_41_83 (M : I ⥤ ModuleCat.{u} R) :
    (colimit M ⊗ N) ≅ colimit (M ⋙ tensorRight N) :=
  proposition_3_36_i_iso (example_3_41_adj N) M

def example_3_41_84 (M : I ⥤ ModuleCat.{u} R) :
    ModuleCat.of R (N ⟶ limit M) ≅ limit (M ⋙ ihom N) :=
  proposition_3_36_ii_iso (example_3_41_adj N) M

theorem example_3_41_84_apply {M P : ModuleCat.{u} R} (f : M ⟶ P)
    (g : ModuleCat.of R (N ⟶ M)) : (ihom N).map f g = g ≫ f :=
  ModuleCat.ihom_map_apply f g

end ANNS.ChapterII
