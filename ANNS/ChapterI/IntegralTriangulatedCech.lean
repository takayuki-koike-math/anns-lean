module

public import ANNS.ChapterI.IntegralSmallSingularOpenCover
public import ANNS.ChapterI.SingularTriangulatedCech

/-! # I.7.24: every abelian coefficient group on actual triangulated open stars -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.SimplicialStars.Triangulation

universe u v w
variable {X : Type u} [TopologicalSpace X] {ι : Type v} (T : Triangulation X ι)

def ordinaryAbelianCechEquiv (F : Type w) [AddCommGroup F] (n : ℕ) :
    AlgebraicTopology.SingularCohomology X F n ≃ₗ[ℤ]
      Integral.CechComplexCoefficients.Cohomology T.openStar F n :=
  Integral.SmallSingular.goodOpenCoverOrdinaryCechEquiv X T.openStar T.isOpen_openStar T.openStar_cover
    F T.tuple_intersection_contractible n

end ANNS.SimplicialStars.Triangulation
