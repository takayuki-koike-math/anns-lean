module

public import ANNS.ChapterI.SmoothSingularConvexContraction
public import ANNS.ChapterI.SimplicialPointComparison

/-! # Actual homology of smooth simplices in a nonempty convex subset

The projection to the singular point and the actual constant smooth
simplex section are inverse on homology, by the constructed simplicial
contraction. This applies in every degree with integer coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SmoothSingular
open SimplicialCochains SimplicialPoint

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) (a : E) (ha : a ∈ U)

def pointSection : point ⟶ subsetSimplicial E E U where
  app n := TypeCat.ofHom (fun _ ↦ constantInSubset a ha n.unop.len)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply subset_ext
    apply ULift.ext
    apply TopCat.hom_ext
    rfl

theorem projection_pointSection : projection (subsetSimplicial E E U) ≫ pointSection a ha=constantSubsetMap a ha := rfl

theorem pointSection_projection : pointSection a ha ≫ projection (subsetSimplicial E E U)=𝟙 point :=
  map_unique _ _

def convexHomologyPointIso (n : ℕ) : (integerComplex (subsetSimplicial E E U)).homology n ≅
    (integerComplex point).homology n where
  hom := SSet.homologyMap (projection (subsetSimplicial E E U)) (ModuleCat.of ℤ (ULift.{u} ℤ)) n
  inv := SSet.homologyMap (pointSection a ha) (ModuleCat.of ℤ (ULift.{u} ℤ)) n
  hom_inv_id := by
    rw [← SSet.homologyMap_comp,projection_pointSection]
    exact ((convexContraction hU a ha).congr_homologyMap (ModuleCat.of ℤ (ULift.{u} ℤ)) n).symm.trans
      (SSet.homologyMap_id _ _ n)
  inv_hom_id := by
    rw [← SSet.homologyMap_comp,pointSection_projection,SSet.homologyMap_id]

include hU a ha in
theorem convex_projection_bijective (n : ℕ) :
    Function.Bijective (SSet.homologyMap (projection (subsetSimplicial E E U))
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom :=
  (convexHomologyPointIso hU a ha n).toLinearEquiv.bijective

end ANNS.SmoothSingular
