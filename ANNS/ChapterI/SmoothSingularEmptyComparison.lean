module

public import ANNS.ChapterI.SmoothSingularConvexComparison
public import ANNS.ChapterI.SimplicialCochainIso

/-! # Empty subsets in the actual smooth/ordinary comparison

The actual simplicial inclusion is an isomorphism when there are no
points. Consequently the convex comparison also holds without a
nonemptiness assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SmoothSingular
open SimplicialCochains

universe u v w
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

theorem ordinary_empty_absurd (a : SimplexCategoryᵒᵖ)
    (s : (SmallSingular.inSubset M ∅ : SSet).obj a) : False := by
  let x : SimplexCategory.toTop.{u}.obj a.unop := Classical.choice inferInstance
  exact (SmallSingular.mem_inSubset_iff M ∅ a s.val).mp s.property x

def emptyOrdinaryIso : subsetSimplicial E M ∅ ≅ (SmallSingular.inSubset M ∅ : SSet) where
  hom := ordinarySubsetMap ∅
  inv := {
    app a := TypeCat.ofHom (fun s ↦ (ordinary_empty_absurd M a s).elim)
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro s; exact (ordinary_empty_absurd M _ s).elim }
  hom_inv_id := by
    ext a : 1
    apply ConcreteCategory.hom_ext
    intro s
    exact (ordinary_empty_absurd M a ((ordinarySubsetMap (E := E) ∅).app a s)).elim
  inv_hom_id := by
    ext a : 1
    apply ConcreteCategory.hom_ext
    intro s
    exact (ordinary_empty_absurd M a s).elim

theorem empty_ordinary_restriction_bijective (F : Type w) [AddCommGroup F] [Module ℂ F] (q : ℕ) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) (M := M) ∅) q) :=
  (cohomologyIso F (emptyOrdinaryIso E M) q).bijective

end ANNS.SmoothSingular

namespace ANNS.SmoothSingular
open SimplicialCochains
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convex_ordinary_restriction_bijective_all (U : Set E) (hU : Convex ℝ U)
    (F : Type v) [AddCommGroup F] [Module ℂ F] (q : ℕ) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) U) q) := by
  by_cases hne : U.Nonempty
  · exact convex_ordinary_restriction_bijective U hU hne F q
  · have he : U=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst U
    exact empty_ordinary_restriction_bijective E E F q

end ANNS.SmoothSingular
