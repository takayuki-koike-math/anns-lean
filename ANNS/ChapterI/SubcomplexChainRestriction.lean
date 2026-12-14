module

public import ANNS.ChapterI.SubcomplexChainEmbedding

/-! # Restricting actual linear and chain maps to preserved subcomplexes

Restriction is defined through the injective chain inclusion, and its
compatibility with that actual inclusion is proved degree by degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SubcomplexChains
open SimplicialCochains

universe u
variable {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    (i j : ℕ) (L : (integerComplex X).X i →ₗ[ℤ] (integerComplex Y).X j)
    (hL : ∀ x,x ∈ chains A i → L x ∈ chains B j)

def restrictLinear : (integerComplex (A : SSet)).X i →ₗ[ℤ] (integerComplex (B : SSet)).X j :=
  (chainsEquiv B j).symm.toLinearMap.comp
    ((L.comp ((inclusion A).f i).hom).codRestrict (chains B j) (fun x ↦ hL _ ⟨x,rfl⟩))

theorem inclusion_restrictLinear (x : (integerComplex (A : SSet)).X i) :
    ((inclusion B).f j).hom (restrictLinear A B i j L hL x)=L (((inclusion A).f i).hom x) := by
  have h := congrArg Subtype.val ((chainsEquiv B j).apply_symm_apply
    ⟨L (((inclusion A).f i).hom x),hL _ ⟨x,rfl⟩⟩)
  exact h

variable (f : integerComplex X ⟶ integerComplex Y)
    (hf : ∀ n x,x ∈ chains A n → (f.f n).hom x ∈ chains B n)

def restrictChainMap : integerComplex (A : SSet) ⟶ integerComplex (B : SSet) where
  f n := ModuleCat.ofHom (restrictLinear A B n n (f.f n).hom (hf n))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply inclusion_injective B j
    change ((inclusion B).f j).hom
      (((integerComplex (B : SSet)).d i j).hom (restrictLinear A B i i (f.f i).hom (hf i) x))=
        ((inclusion B).f j).hom
          (restrictLinear A B j j (f.f j).hom (hf j) (((integerComplex (A : SSet)).d i j).hom x))
    rw [inclusion_boundary,inclusion_restrictLinear,inclusion_restrictLinear,inclusion_boundary]
    exact congrArg (fun k : (integerComplex X).X i ⟶ (integerComplex Y).X j ↦
      k.hom (((inclusion A).f i).hom x)) (f.comm i j)

theorem restrictChainMap_inclusion : restrictChainMap A B f hf ≫ inclusion B=inclusion A ≫ f := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact inclusion_restrictLinear A B n n (f.f n).hom (hf n) x

end ANNS.SubcomplexChains
