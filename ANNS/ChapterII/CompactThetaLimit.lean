module

public import ANNS.ChapterII.CompactThetaZero

/-! # ANNS II.3.112. The canonical morphism from the filtered colimit of the cohomology presheaf -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Along

variable {F : AbSheaf X} {Z : Set X}

variable {U V : Opens X} {G : AbSheaf X} {n : ℕ}
open Trace

abbrev Neighborhood (Z : Set X) := { V : Opens X // Z ⊆ (V : Set X) }

instance cofiltered (Z : Set X) : IsCofiltered (Neighborhood Z) where
  nonempty := ⟨⟨⊤,fun _ _ ↦ trivial⟩⟩
  cone_objs U V :=
    ⟨⟨U.val ⊓ V.val, Set.subset_inter U.property V.property⟩,
      homOfLE (show U.val ⊓ V.val ≤ U.val from inf_le_left),
      homOfLE (show U.val ⊓ V.val ≤ V.val from inf_le_right),trivial⟩
  cone_maps U V _ _ := ⟨U,𝟙 _,by subsingleton⟩

def opensOf (Z : Set X) : Neighborhood Z ⥤ Opens X where
  obj V := V.val
  map i := homOfLE (leOfHom i)

def system (Z : Set X) (F : AbSheaf X) (n : ℕ) : (Neighborhood Z)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (opensOf Z).op ⋙ Sheaf.cohomologyPresheaf.{u} F n

def cone (Z : Set X) (F : AbSheaf X) (n : ℕ) : Cocone (system Z F n) where
  pt := AddCommGrpCat.of (Hs (Trace.inv Z F) n)
  ι :=
    { app := fun V ↦ AddCommGrpCat.ofHom (theta V.unop.property F n)
      naturality := by
        intro V U i
        apply ConcreteCategory.hom_ext
        intro x
        exact theta_res U.unop.property V.unop.property (leOfHom i.unop) x }

def comparison (Z : Set X) (F : AbSheaf X) (n : ℕ) :
    colimit (system Z F n) ⟶ AddCommGrpCat.of (Hs (Trace.inv Z F) n) :=
  colimit.desc _ (cone Z F n)

theorem comparison_apply (V : Neighborhood Z) (x : ambient F V.val n) :
    comparison Z F n (colimit.ι (system Z F n) (op V) x) = theta V.property F n x := by
  rw [← ConcreteCategory.comp_apply,comparison,colimit.ι_desc]
  rfl

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
