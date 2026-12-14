module

import ANNS.ChapterI.GraphTransport

/-! ANNS Example I.7.15. Extending the combinatorial data. -/

noncomputable section
open ANNS

open CWGraph Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Topology.CWComplex (univ : Set X)] [Topology.CWComplex (univ : Set Y)]
    [T2Space X] [T2Space Y]

example (h : Simple X) (k : Simple Y) (a : graph X ≃g graph Y) :
    ∃ e : X ≃ₜ Y, ∀ v : Vertex X, e (vertex v) = vertex (a v) :=
  ⟨example_7_15 h k a,example_7_15_vertex h k a⟩
