import ANNS.ChapterIII.ChernConnections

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


variable (E : Object A m) (U : Opens X)

example [T2Space X] [SecondCountableTopology X] :
    ∃ h : E.data.Metric, ∃! D : E.data.Connection, h.Compatible D ∧ D.HasDbar :=
  E.data.chern_exists

variable (h : E.data.Metric)

example : ∃! D : E.data.Connection, h.Compatible D ∧ D.HasDbar :=
  h.proposition_2_20

example (p q : ℕ) (v : E.data.Form U p q) :
    h.connection.D U (E.data.asMixed U p q v) =
      E.data.asMixed U (p+1) q (h.partialH U p q v) +
      E.data.asMixed U p (q+1) (E.data.dbar U p q v) :=
  h.decomposition v

example (v : E.data.MixedForm U) :
    h.connection.D U (h.connection.D U v) = (h.Θ U).wedge v :=
  h.square v

example (a : E.data.Inside U) :
    Bidegree.WithFrame.Connection.Typed 1 1 ((h.Θ U).val a) :=
  h.theta_type a

example (g : A.Pure n) (x : X) :
    letI := g.charted
    ∀ u v : TangentSpace 𝓘(ℝ,H n) x, ∀ s t : E.V x,
      h.form x (h.onTangent g x u v s) t = h.form x s (h.onTangent g x u v t) :=
  h.tangent_hermitian g x
