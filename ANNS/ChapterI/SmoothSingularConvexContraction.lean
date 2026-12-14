module

public import ANNS.ChapterI.SmoothSingularAffineHomotopy
public import ANNS.ChapterI.SmoothSingularConstants
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-! # A proved simplicial contraction of smooth simplices in a convex subset

The contraction uses affine time parameters and actual smooth extensions.
All simplicial identities and both endpoints hold on actual maps, so
mathlib supplies the chain homotopy without a separate prism assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function CategoryTheory MonoidalCategory Convexity
open scoped ContDiff Manifold Simplicial

namespace ANNS.SmoothSingular
open SimplexCurrents

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) (a : E) (ha : a ∈ U)

def convexHomotopySimplex {n : ℕ} (s : (subsetSimplicial E E U) _⦋n⦌) (t : Δ[1] _⦋n⦌) :
    (subsetSimplicial E E U) _⦋n⦌ :=
  toSubset (blend (simplexOfSubset s) a t)
    (blend_mem hU (simplexOfSubset s) (simplexOfSubset_mem s) a ha t)

theorem convexHomotopySimplex_apply {n : ℕ} (s : (subsetSimplicial E E U) _⦋n⦌)
    (t : Δ[1] _⦋n⦌) (x : SimplexCategory.toTop.obj ⦋n⦌) :
    (convexHomotopySimplex hU a ha s t).val.val.down.hom x=
      (1-(x.down.map t).weights 1) • s.val.val.down.hom x+(x.down.map t).weights 1 • a := by
  change (ordinary (blend (simplexOfSubset s) a t)).down.hom x=_
  rw [ordinary_apply,blend_apply,intervalParameter_standard]
  have he := congrArg (fun σ ↦ σ.down.hom x) (ordinary_simplexOfSubset s)
  change (simplexOfSubset s).val (fromStandard _ x.down)=s.val.val.down.hom x at he
  rw [he]

def convexHomotopyMap : subsetSimplicial E E U ⊗ Δ[1] ⟶ subsetSimplicial E E U where
  app _ := TypeCat.ofHom (fun z ↦ convexHomotopySimplex hU a ha z.1 z.2)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply subset_ext
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change (convexHomotopySimplex hU a ha
      ((subsetSimplicial E E U).map f z.1) (Δ[1].map f z.2)).val.val.down.hom x=
        (convexHomotopySimplex hU a ha z.1 z.2).val.val.down.hom
          (ULift.up (x.down.map f.unop.toOrderHom))
    rw [convexHomotopySimplex_apply,convexHomotopySimplex_apply]
    change (1-(x.down.map ((SSet.stdSimplex.objEquiv z.2).toOrderHom ∘ f.unop.toOrderHom)).weights 1) •
        z.1.val.val.down.hom (ULift.up (x.down.map f.unop.toOrderHom))+
        (x.down.map ((SSet.stdSimplex.objEquiv z.2).toOrderHom ∘ f.unop.toOrderHom)).weights 1 • a=_
    rw [StdSimplex.map_comp]
    rfl

def convexContraction : SSet.Homotopy (𝟙 (subsetSimplicial E E U)) (constantSubsetMap a ha) where
  h := convexHomotopyMap hU a ha
  h₀ := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro s
    apply subset_ext
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change (convexHomotopySimplex hU a ha s (SSet.ι₀.app _ s).2).val.val.down.hom x=s.val.val.down.hom x
    rw [convexHomotopySimplex_apply]
    change (1-(x.down.map (fun _ ↦ (0 : Fin 2))).weights 1) • s.val.val.down.hom x+
      (x.down.map (fun _ ↦ (0 : Fin 2))).weights 1 • a=_
    simp [StdSimplex.map_const]
  h₁ := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro s
    apply subset_ext
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change (convexHomotopySimplex hU a ha s (SSet.ι₁.app _ s).2).val.val.down.hom x=a
    rw [convexHomotopySimplex_apply]
    change (1-(x.down.map (fun _ ↦ (1 : Fin 2))).weights 1) • s.val.val.down.hom x+
      (x.down.map (fun _ ↦ (1 : Fin 2))).weights 1 • a=a
    simp [StdSimplex.map_const]
  rel := by ext _ ⟨⟨_,⟨⟩⟩,_⟩

end ANNS.SmoothSingular
