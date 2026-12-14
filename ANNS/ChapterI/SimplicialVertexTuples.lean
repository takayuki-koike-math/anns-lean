module

public import ANNS.ChapterI.SimplicialCochainEvaluation

/-! # The actual simplicial set of finite ordered vertex tuples

Faces delete a vertex and degeneracies repeat one. This auxiliary
simplicial set is used to construct affine subdivision chains before
mapping them into the actual singular simplicial set.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.VertexTuples

universe u

def simplicial (V : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len+1) → V
  map f := TypeCat.ofHom (fun v ↦ v ∘ f.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {V W : Type u}

def map (f : V → W) : simplicial V ⟶ simplicial W where
  app _ := TypeCat.ofHom (fun v ↦ f ∘ v)
  naturality _ _ _ := rfl

theorem face_apply (n : ℕ) (v : Fin (n+2) → V) (i : Fin (n+2)) :
    (simplicial V).δ i v=v ∘ i.succAbove := rfl

theorem map_apply (f : V → W) (n : ℕ) (v : Fin (n+1) → V) :
    (map f).app (Opposite.op ⦋n⦌) v=f ∘ v := rfl

theorem map_id : map (id : V → V)=𝟙 (simplicial V) := rfl

theorem map_comp {Z : Type u} (f : V → W) (g : W → Z) : map (g ∘ f)=map f ≫ map g := rfl

end ANNS.VertexTuples
