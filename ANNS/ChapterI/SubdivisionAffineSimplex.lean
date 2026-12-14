module

public import ANNS.ChapterI.SimplicialVertexTuples
public import ANNS.ChapterI.SmallSingularLebesgue
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-! # Actual affine simplex maps for the subdivision construction

Finite convex combinations are continuous in the existing standard
simplex topology. The realization sends a vertex tuple to its actual
continuous affine singular simplex and commutes with every simplex map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Convexity
open scoped Simplicial BigOperators Classical

namespace ANNS.SubdivisionAffine

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem combination_weights (v : I → StdSimplex ℝ J) (w : StdSimplex ℝ I) (j : J) :
    (w.iConvexComb v).weights j=∑ i,w.weights i*(v i).weights j := by
  have he : (w.iConvexComb v).weights=∑ i,w.weights i • (v i).weights := by
    simp [iConvexComb,StdSimplex.weights_sConvexComb,StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index,add_smul,Finsupp.sum_fintype]
  simpa using congrArg (fun a : J →₀ ℝ ↦ a j) he

theorem continuous_combination (v : I → StdSimplex ℝ J) :
    Continuous (fun w : StdSimplex ℝ I ↦ w.iConvexComb v) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ J).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro j
  change Continuous (fun w : StdSimplex ℝ I ↦ (w.iConvexComb v).weights j)
  simp only [combination_weights]
  fun_prop

omit [Fintype J] in
theorem subBarycenter_weights (S : Finset J) (hS : S.Nonempty) (j : J) :
    (StdSimplex.subBarycenter (K := ℝ) S hS).weights j=
      if j ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  simp [StdSimplex.weights_subBarycenter,Finsupp.single_apply]

universe u
variable (J : Type u) [Fintype J]

def realizeSimplex {n : ℕ} (v : Fin (n+1) → StdSimplex ℝ J) :
    (SmallSingular.singular (StdSimplex ℝ J)) _⦋n⦌ :=
  ULift.up (TopCat.ofHom ⟨fun x ↦ x.down.iConvexComb v,
    (continuous_combination v).comp continuous_uliftDown⟩)

def realization : VertexTuples.simplicial (StdSimplex ℝ J) ⟶ SmallSingular.singular (StdSimplex ℝ J) where
  app _ := TypeCat.ofHom (realizeSimplex J)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (iConvexComb_map x.down f.unop.toOrderHom v).symm

theorem realizeSimplex_apply {n : ℕ} (v : Fin (n+1) → StdSimplex ℝ J)
    (x : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (realizeSimplex J v).down.hom x=x.down.iConvexComb v := rfl

end ANNS.SubdivisionAffine
