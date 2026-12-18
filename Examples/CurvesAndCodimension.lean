import ANNS.ChapterIII.CurvesAndCodimension

noncomputable section

open ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open TopologicalSpace Filter Set
open scoped Topology Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
open NodalCubic

-- The parameter map is a morphism to the reduced space, including at the node.
example : Atlas.Ramification.FiniteMap mapToCurve ∧ Function.Surjective mapToCurve.val.base :=
  ⟨finite,onto⟩

example (q : P 2) (hq : q ∈ curve) (hn : q ≠ node) :
    (ProjectiveAtlas.standard 2).RegularAt (ProjectiveAtlas.standard 1) inverse q ∧
      nu (inverse q) = q := parametrization.2.2.2.2.2.2 q hq hn

example : Branches.GloballyIrreducible J.object ∧ ¬ Branches.IrreducibleAt J.object origin :=
  ⟨global_irreducible,reducible⟩

example (Z : SetGerm J.object origin) (h : Branches.Component J.object origin ⊤ Z) :
    (Z = localBranch 1 ∨ Z = localBranch (-1)) ∧ Dimension.ofGerm J.object origin Z = 1 :=
  ⟨(two.iff_component curve_space).mp h,all_dimension h⟩

example : HasDerivAt (ordinate (-1)) (-1) 0 := tangent _

end

section
open Dimension

example (p : (ThickLine.power 1).base) :
    ThickLine.w 1 p ≠ 0 ∧ ThickLine.w 1 p ^ 2 = 0 ∧ SingularAt (ThickLine.power 1).object p :=
  double_line.2.2.2.2 p

example : (Branches.components Mixed.modelSpace.1
    (Branches.analytic_top Mixed.modelSpace.1 Mixed.vertex)).card = 2 :=
  Mixed.two.card Mixed.modelSpace.1

example : Codimension.codim Mixed.ambient.object (Mixed.plane ∪ Mixed.axis) = 1 ∧
    ¬ Codimension.Hypersurface Mixed.ambient.object (Mixed.plane ∪ Mixed.axis) :=
  ⟨Codimension.mixed_codim,Codimension.mixed_not_hypersurface⟩

end

example (R : LocRingSpC) (h : ComplexCurve R) (hs : NonSingular R)
    (hc : ConnectedSpace R.space) : IsRiemannSurface R :=
  remark_2_50.mp ⟨h,hs,hc⟩

example : Codimension.Hypersurface Node.A.object (Node.axis 0 ∪ Node.axis 1) ∧
    SingularAt Node.J.object Node.origin :=
  ⟨Codimension.crossing,Node.singular⟩
