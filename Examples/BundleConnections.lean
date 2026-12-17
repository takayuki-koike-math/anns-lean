import ANNS.ChapterIII.BundleConnections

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


open Bidegree.WithFrame.Connection Matrix

variable (E : Object A m) (U : Opens X)

example : E.data.SmoothSection U ≃ E.data.Form U 0 0 :=
  E.data.smoothEquiv U

example : E.data.SectionConnection ≃ E.data.Connection :=
  E.data.definition_2_19

variable (D : E.data.Connection)

example {f : X → ℂ} (hf : E.data.SmoothOn U f) (s : E.data.Form U 0 0) :
    (D.connection U (hf.mul s)).val =
      hf.form.exterior.wedge (E.data.asMixed U 0 0 s) + hf.form.wedge (D.connection U s).val :=
  D.leibniz hf s

example (v : E.data.MixedForm U) (a : E.data.Inside U) :
    (D.D U (D.D U v)).val a = curvature (D.localOp a.val).matrix *ᵥ v.val a :=
  D.formula_146 v a

example (a b : E.data.Display) (h : a.base ≤ b.base) :
    pullM (a.substitution b h) m (curvature (D.localOp b).matrix) =
      a.inverseTransition b h * curvature (D.localOp a).matrix * a.transitionForm b h :=
  D.change_curvature a b h

example : (D.D U).comp (D.D U) = (D.tensor U).wedge := D.square U
