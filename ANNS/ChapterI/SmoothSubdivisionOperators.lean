module

public import ANNS.ChapterI.SmoothSingularSubdivisionPreserves
public import ANNS.ChapterI.SubcomplexChainRestriction

/-! # Actual subdivision and correction on smooth singular chains

Both operators are restrictions of the already constructed ordinary
operators. Their equations follow through the proved injective actual
inclusion, so the ordinary and smooth constructions agree literally.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SmoothSubdivision
open SimplicialCochains SubcomplexChains SmoothSingular

universe u v
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

abbrev Chains (n : ℕ) := (integerComplex (simplicial E M)).X n

def subdivision (n : ℕ) : Chains E M n →ₗ[ℤ] Chains E M n :=
  restrictLinear (subcomplex E M) (subcomplex E M) n n (SingularSubdivision.subdivision M n)
    (fun _ hx ↦ SmoothSingular.subdivision_preserves n hx)

def correction (n : ℕ) : Chains E M n →ₗ[ℤ] Chains E M (n+1) :=
  restrictLinear (subcomplex E M) (subcomplex E M) n (n+1) (SingularSubdivision.correction M n)
    (fun _ hx ↦ SmoothSingular.correction_preserves n hx)

theorem inclusion_subdivision (n : ℕ) (x : Chains E M n) :
    ((inclusion (subcomplex E M)).f n).hom (subdivision E M n x)=
      SingularSubdivision.subdivision M n (((inclusion (subcomplex E M)).f n).hom x) :=
  inclusion_restrictLinear _ _ _ _ _ _ x

theorem inclusion_correction (n : ℕ) (x : Chains E M n) :
    ((inclusion (subcomplex E M)).f (n+1)).hom (correction E M n x)=
      SingularSubdivision.correction M n (((inclusion (subcomplex E M)).f n).hom x) :=
  inclusion_restrictLinear _ _ _ _ _ _ x

def subdivisionMap : integerComplex (simplicial E M) ⟶ integerComplex (simplicial E M) :=
  restrictChainMap (subcomplex E M) (subcomplex E M) (SingularSubdivision.subdivisionMap M)
    (fun n _ hx ↦ SmoothSingular.subdivision_preserves n hx)

theorem subdivisionMap_component (n : ℕ) : (subdivisionMap E M).f n=ModuleCat.ofHom (subdivision E M n) := rfl

theorem subdivision_zero (x : Chains E M 0) : subdivision E M 0 x=x := by
  apply inclusion_injective (subcomplex E M) 0
  rw [inclusion_subdivision,SingularSubdivision.subdivision_zero]

theorem correction_zero (x : Chains E M 0) : correction E M 0 x=0 := by
  apply inclusion_injective (subcomplex E M) 1
  rw [inclusion_correction,SingularSubdivision.correction_zero,map_zero]

theorem correction_boundary_zero (x : Chains E M 0) :
    ((integerComplex (simplicial E M)).d 1 0).hom (correction E M 0 x)=x-subdivision E M 0 x := by
  rw [correction_zero,map_zero,subdivision_zero,sub_self]

theorem correction_boundary (n : ℕ) (x : Chains E M (n+1)) :
    ((integerComplex (simplicial E M)).d (n+2) (n+1)).hom (correction E M (n+1) x)=
      x-subdivision E M (n+1) x-correction E M n (((integerComplex (simplicial E M)).d (n+1) n).hom x) := by
  apply inclusion_injective (subcomplex E M) (n+1)
  rw [inclusion_boundary,inclusion_correction,map_sub,map_sub,inclusion_subdivision,
    inclusion_correction,inclusion_boundary]
  exact SingularSubdivision.correction_boundary M n _

end ANNS.SmoothSubdivision
