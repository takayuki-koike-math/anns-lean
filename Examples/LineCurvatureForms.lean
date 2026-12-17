import ANNS.ChapterIII.LineCurvatureForms

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open TopologicalSpace CategoryTheory CategoryTheory.Limits
open HolBundle Bidegree Bidegree.WithFrame

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


variable (L : Object A 1) (U : Opens X) (h h' : L.data.Metric)

example (a : L.data.Display) :
    (Complex.I / (2 * (Real.pi : ℂ))) • h.lineTheta a =
      d (direction a.domain) (dc (direction a.domain) (h.localWeight a)) :=
  h.formula_149 a

example (x : X) (u v : L.V x) :
    h'.form x u v = (Real.exp (-h.ψ h' x) : ℂ) * h.form x u v :=
  h.rescale h' x u v

example : L.data.realD U 1 (h.realPrimitive h' U) = h'.chernReal U - h.chernReal U :=
  h.exact_difference h' U

example : (h'.realClass U : L.data.DR U 2) = h.realClass U :=
  h.mini_2_21 h' U
