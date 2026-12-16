module

public import ANNS.ChapterII.UnitBoundaryWinding
public import ANNS.ChapterII.FlatChernPeriods

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. Change of coefficients on a single loop. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.LogForm

open ANNS.AlgebraicTopology Integral.SimplicialCochains ChainCohomology
open OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.DegreeOne

theorem loop_change {M : TopCat.{0}} {x : M} (p : Path x x)
    {F G : Type} [AddCommGroup F] [AddCommGroup G] (φ : F →ₗ[ℤ] G)
    (z : SingularCohomology M F 1) :
    loopValue p G (ordinaryCoefficientMap (simplices M) φ 1 z) = φ (loopValue p F z) := by
  rw [← eval_loop,← eval_loop]
  let K := integralSingularComplex M
  exact congrArg (fun u ↦ u (homologyQuotientEquiv K 1 (Hurewicz.map x (loopClass p)).toAdd))
    (DualHomology.iota_natural (K.sc 1).f.hom (K.sc 1).g.hom (boundary_comp K 1) φ z)

end ANNS.ChapterII.Primitive.LogForm
