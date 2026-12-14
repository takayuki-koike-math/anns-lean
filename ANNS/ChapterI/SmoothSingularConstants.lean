module

public import ANNS.ChapterI.SmoothSingularInSubset
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-! # Actual constant smooth simplices and constant simplicial maps -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set CategoryTheory
open scoped ContDiff Manifold Simplicial

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

def constant (a : M) (n : ℕ) : Simplex E M n :=
  ofNear {
    map := fun _ ↦ a
    neighborhood := univ
    isOpen := isOpen_univ
    contains := subset_univ _
    smooth := contMDiffOn_const }

theorem constant_apply (a : M) (n : ℕ) (x : SimplexCurrents.simplex n) :
    (constant (E := E) a n).val x=a := rfl

def constantInSubset {U : Set M} (a : M) (ha : a ∈ U) (n : ℕ) :
    (subsetSimplicial E M U) _⦋n⦌ := toSubset (constant a n) (fun _ ↦ ha)

def constantSubsetMap {U : Set M} (a : M) (ha : a ∈ U) :
    subsetSimplicial E M U ⟶ subsetSimplicial E M U where
  app n := TypeCat.ofHom (fun _ ↦ constantInSubset a ha n.unop.len)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply subset_ext
    apply ULift.ext
    apply TopCat.hom_ext
    rfl

theorem constantSubsetMap_apply {U : Set M} (a : M) (ha : a ∈ U) (n : ℕ)
    (s : (subsetSimplicial E M U) _⦋n⦌) (x : SimplexCategory.toTop.obj ⦋n⦌) :
    ((constantSubsetMap (E := E) a ha).app _ s).val.val.down.hom x=a := rfl

end ANNS.SmoothSingular
