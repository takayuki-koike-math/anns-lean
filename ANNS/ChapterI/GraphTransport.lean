module

public import ANNS.ChapterI.GraphOrientation

/-! # Extending graph isomorphisms across each closed edge
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.CWGraph

open Metric
variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
variable {Y : Type v} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
variable (h : Simple X) (k : Simple Y) (a : graph X ≃g graph Y)

def transport (h : Simple X) (a : graph X ≃g graph Y) (x : X) : Y :=
  Sum.elim (fun v ↦ vertex (a v))
    (fun b : Edge X × Interval ↦ path (edgeMap h a b.1) (flip h a b.1 b.2))
    ((decomposition h.one).symm x)

theorem transport_vertex (v : Vertex X) : transport h a (vertex v) = vertex (a v) := by
  change transport h a ((decomposition h.one) (.inl v)) = _
  rw [transport,Equiv.symm_apply_apply]
  rfl

theorem transport_interior (e : Edge X) (s : Interval) :
    transport h a (path e s) = path (edgeMap h a e) (flip h a e s) := by
  change transport h a ((decomposition h.one) (.inr (e,s))) = _
  rw [transport,Equiv.symm_apply_apply]
  rfl

theorem transport_source (e : Edge X) :
    transport h a (path e (-1)) = path (edgeMap h a e) (flip h a e (-1)) := by
  rw [source,transport_vertex,flip]
  split
  · rename_i he
    rw [id_eq,source,he]
  · rename_i he
    rw [neg_neg,target,(reverse h a e he).2]

theorem transport_target (e : Edge X) :
    transport h a (path e 1) = path (edgeMap h a e) (flip h a e 1) := by
  rw [target,transport_vertex,flip]
  split
  · rename_i he
    rw [id_eq,target,forward h a e he]
  · rename_i he
    rw [source,(reverse h a e he).1]

theorem transport_edge (e : Edge X) (s : ℝ) (hs : s ∈ Segment) :
    transport h a (path e s) = path (edgeMap h a e) (flip h a e s) := by
  rcases hs.1.eq_or_lt with h₁ | h₁
  · rw [← h₁]; exact transport_source h a e
  rcases hs.2.eq_or_lt with h₂ | h₂
  · rw [h₂]; exact transport_target h a e
  exact transport_interior h a e ⟨s,h₁,h₂⟩

theorem transport_continuous [T2Space X] : Continuous (transport h a) := by
  apply continuous_of_edges h.one
  intro e
  apply ((path_continuous (edgeMap h a e)).comp (flip_continuous h a e).continuousOn
    (flip_closed h a e)).congr
  exact fun s hs ↦ transport_edge h a e s hs

theorem transport_inverse : LeftInverse (transport k a.symm) (transport h a) := by
  intro x
  obtain ⟨v | ⟨e,s⟩,rfl⟩ := point_surjective h.one x
  · change transport k a.symm (transport h a (vertex v)) = vertex v
    rw [transport_vertex,transport_vertex,a.symm_apply_apply]
  · change transport k a.symm (transport h a (path e s)) = path e s
    rw [transport_interior,transport_edge _ _ _ _ (Ioo_subset_Icc_self (flip_open h a e s.property)),
      flip_inverse,edge_inverse]

variable [T2Space X] [T2Space Y]

/-- ANNS I.7.15. Every combinatorial isomorphism of simple CW graphs extends
to a homeomorphism of spaces. No local finiteness is needed. -/
def example_7_15 (h : Simple X) (k : Simple Y) (a : graph X ≃g graph Y) : X ≃ₜ Y where
  toFun := transport h a
  invFun := transport k a.symm
  left_inv := transport_inverse h k a
  right_inv := transport_inverse k h a.symm
  continuous_toFun := transport_continuous h a
  continuous_invFun := transport_continuous k a.symm

theorem example_7_15_vertex (v : Vertex X) :
    example_7_15 h k a (vertex v) = vertex (a v) := transport_vertex h a v

theorem example_7_15_edge (e : Edge X) :
    example_7_15 h k a '' closedCell 1 e = closedCell 1 (edgeMap h a e) := by
  rw [closed_edge,closed_edge]
  ext y
  constructor
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨⟨_,flip_closed h a e s.property⟩,(transport_edge h a e s s.property).symm⟩
  · rintro ⟨s,rfl⟩
    let f := edgeMap h a e
    let t : Segment := ⟨_,flip_closed k a.symm f s.property⟩
    refine ⟨path e t,⟨t,rfl⟩,transport_edge h a e t t.property |>.trans ?_⟩
    have he : flip h a e t = s := by
      have hh := flip_inverse k h a.symm f s
      rw [show edgeMap k a.symm f = e from edge_inverse h k a e] at hh
      exact hh
    rw [he]
    rfl

end ANNS.CWGraph
