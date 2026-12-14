module

public import ANNS.ChapterI.SmallSingularSubcomplex

/-! # Restriction to a containing simplicial subcomplex changes no simplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SimplicialSubcomplex

universe u
variable {X : SSet.{u}} (A B : X.Subcomplex) (h : B ≤ A)

def preimageIso : (B.preimage A.ι : SSet) ≅ (B : SSet) where
  hom := B.fromPreimage A.ι
  inv := {
    app n := TypeCat.ofHom (fun s ↦ ⟨⟨s.val,h n s.property⟩,s.property⟩)
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro s; rfl }
  hom_inv_id := by ext n : 1; apply ConcreteCategory.hom_ext; intro s; rfl
  inv_hom_id := by ext n : 1; apply ConcreteCategory.hom_ext; intro s; rfl

theorem preimageIso_hom_val (n : ℕ) (s : (B.preimage A.ι : SSet) _⦋n⦌) :
    ((preimageIso A B h).hom.app _ s).val=s.val.val := rfl

end ANNS.SimplicialSubcomplex
