module

public import ANNS.ChapterII.IndexSystemFunctors
public import Mathlib.CategoryTheory.Filtered.Final

/-! # ANNS II.3.19: canonical limits after restriction to a cofinal subset

The inclusion is proved final and its opposite initial. Mathlib supplies
the universal-property isomorphisms; their maps are the actual restriction
and colimit maps, not chosen isomorphisms of the resulting objects.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite

namespace ANNS.ChapterII

universe u v w
variable {I : Type u} [PartialOrder I] (S : Set I)

def cofinalInclusion : S ⥤ I where
  obj := Subtype.val
  map f := homOfLE (leOfHom f)

variable [Nonempty I] [IsDirectedOrder I] (hS : CofinalIndices I S)

include hS in
theorem cofinalInclusion_final : (cofinalInclusion S).Final := by
  have hd := directed_cofinal_subset I S hS
  let := hd.1
  let := hd.2
  apply Functor.final_of_exists_of_isFiltered
  · intro i
    obtain ⟨j, hj, hij⟩ := hS i
    exact ⟨⟨j, hj⟩, ⟨homOfLE hij⟩⟩
  · intro i j f g
    exact ⟨j, 𝟙 j, Subsingleton.elim _ _⟩

include hS in
theorem cofinalInclusion_op_initial : (cofinalInclusion S).op.Initial := by
  let := cofinalInclusion_final S hS
  infer_instance

variable {C : Type v} [Category.{w} C]

def cofinalInductiveLimitIso (F : I ⥤ C) [HasColimit F] :
    letI := cofinalInclusion_final S hS
    colimit (cofinalInclusion S ⋙ F) ≅ colimit F := by
  letI := cofinalInclusion_final S hS
  exact Functor.Final.colimitIso (cofinalInclusion S) F

def cofinalProjectiveLimitIso (F : Iᵒᵖ ⥤ C) [HasLimit F] :
    letI := cofinalInclusion_op_initial S hS
    limit F ≅ limit ((cofinalInclusion S).op ⋙ F) := by
  letI := cofinalInclusion_op_initial S hS
  exact (Functor.Initial.limitIso (cofinalInclusion S).op F).symm

theorem cofinalInductiveLimitIso_ι (F : I ⥤ C) [HasColimit F] (j : S) :
    letI := cofinalInclusion_final S hS
    colimit.ι (cofinalInclusion S ⋙ F) j ≫ (cofinalInductiveLimitIso S hS F).hom =
      colimit.ι F j.val := by
  let := cofinalInclusion_final S hS
  exact Functor.Final.ι_colimitIso_hom (cofinalInclusion S) F j

theorem cofinalProjectiveLimitIso_π (F : Iᵒᵖ ⥤ C) [HasLimit F] (j : Sᵒᵖ) :
    letI := cofinalInclusion_op_initial S hS
    (cofinalProjectiveLimitIso S hS F).hom ≫ limit.π ((cofinalInclusion S).op ⋙ F) j =
      limit.π F (op j.unop.val) := by
  let := cofinalInclusion_op_initial S hS
  exact limit.pre_π F (cofinalInclusion S).op j

end ANNS.ChapterII
