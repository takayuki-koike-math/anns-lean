module

public import ANNS.ChapterI.SingularHomology

/-! # ANNS I.7.9: the boundary of a path is its terminal point minus its initial point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open CategoryTheory Limits

namespace ANNS.AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) {X : Type w} [TopologicalSpace X]

/-- A point as the inclusion of its summand in the actual singular zero-chains. -/
def pointChain (x : X) : R ⟶ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).X 0 :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)

/-- A path as a singular one-simplex, via the standard-simplex/interval homeomorphism. -/
def pathChain {x y : X} (p : Path x y) :
    R ⟶ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).X 1 :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (TopCat.toSSetObj₁Equiv.symm ((TopCat.pathEquiv (X := TopCat.of X)).symm p).hom)

/-- I.7.9: the alternating-face boundary has exactly ANNS's sign convention. -/
theorem pathChain_boundary {x y : X} (p : Path x y) :
    pathChain R p ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d 1 0 =
      pointChain R y - pointChain R x := by
  simp [pathChain, SSet.ιChainComplex_d, Fin.sum_univ_two, pointChain, sub_eq_add_neg,
    TopCat.pathEquiv, TopCat.I.homeomorph]
  change (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (p 1)) +
      -(TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (p 0)) = _
  rw [p.target, p.source]

/-- Every loop is a singular one-cycle, as claimed in I.7.9. -/
theorem loopChain_boundary (x : X) (p : Path x x) :
    pathChain R p ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d 1 0 = 0 := by
  rw [pathChain_boundary, sub_self]

end ANNS.AlgebraicTopology
