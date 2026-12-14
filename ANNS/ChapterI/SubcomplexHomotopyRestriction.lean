module

public import ANNS.ChapterI.SubcomplexChainRestriction
public import Mathlib.Algebra.Homology.Homotopy

/-! # Restriction of an actual support-preserving chain homotopy

Every component is restricted through the injective actual chain inclusion.
The homotopy identity is transported using the proved inclusion identities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
open scoped Simplicial

namespace ANNS.SubcomplexChains
open SimplicialCochains

universe u
variable {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    (f g : integerComplex X ⟶ integerComplex Y)
    (hf : ∀ n x,x ∈ chains A n → (f.f n).hom x ∈ chains B n)
    (hg : ∀ n x,x ∈ chains A n → (g.f n).hom x ∈ chains B n)
    (H : Homotopy f g)
    (hH : ∀ i j x,x ∈ chains A i → (H.hom i j).hom x ∈ chains B j)

def restrictHomotopy : Homotopy (restrictChainMap A B f hf) (restrictChainMap A B g hg) where
  hom i j := ModuleCat.ofHom (restrictLinear A B i j (H.hom i j).hom (hH i j))
  zero i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply inclusion_injective B j
    change ((inclusion B).f j).hom (restrictLinear A B i j (H.hom i j).hom (hH i j) x)=
      ((inclusion B).f j).hom 0
    rw [map_zero,inclusion_restrictLinear,H.zero i j hij]
    rfl
  comm n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply inclusion_injective B n
    change ((inclusion B).f n).hom (restrictLinear A B n n (f.f n).hom (hf n) x)=
      ((inclusion B).f n).hom
        ((restrictLinear A B ((ComplexShape.down ℕ).next n) n
            (H.hom ((ComplexShape.down ℕ).next n) n).hom (hH _ _)
              (((integerComplex (A : SSet)).d n ((ComplexShape.down ℕ).next n)).hom x)+
          ((integerComplex (B : SSet)).d ((ComplexShape.down ℕ).prev n) n).hom
            (restrictLinear A B n ((ComplexShape.down ℕ).prev n)
              (H.hom n ((ComplexShape.down ℕ).prev n)).hom (hH _ _) x))+
          restrictLinear A B n n (g.f n).hom (hg n) x)
    rw [map_add,map_add,inclusion_restrictLinear,inclusion_restrictLinear,
      inclusion_boundary,inclusion_boundary,inclusion_restrictLinear,inclusion_restrictLinear]
    exact congrArg (fun k : (integerComplex X).X n ⟶ (integerComplex Y).X n ↦
      k.hom (((inclusion A).f n).hom x)) (H.comm n)

theorem restrictChainMap_id :
    restrictChainMap A A (𝟙 (integerComplex X)) (fun _ _ hx ↦ hx)=𝟙 (integerComplex (A : SSet)) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply inclusion_injective A n
  exact inclusion_restrictLinear A A n n LinearMap.id (fun _ hx ↦ hx) x

end ANNS.SubcomplexChains
