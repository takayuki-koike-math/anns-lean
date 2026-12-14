module

public import ANNS.ChapterI.CWSimplicial
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # ANNS I.7.15 — endpoints, loops and multiple edges of a CW graph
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

variable (X) in
abbrev Vertex := cell (univ : Set X) 0

variable (X) in
abbrev Edge := cell (univ : Set X) 1

variable (X) in
def OneDimensional : Prop := ∀ n, 1 < n → IsEmpty (cell (univ : Set X) n)

def vertex (i : Vertex X) := Topology.RelCWComplex.map 0 i ![]
def path (e : Edge X) (s : ℝ) := Topology.RelCWComplex.map 1 e (fun _ ↦ s)

theorem vertex_injective : Injective (vertex (X := X)) := injective_map_zero _

theorem endpoints (e : Edge X) :
    ∃ v w : Vertex X, vertex v = path e (-1) ∧ vertex w = path e 1 := by
  obtain ⟨f,h⟩ := CWComplex.cellFrontier_subset_finite_closedCell 1 e
  simp only [cellFrontier_one_eq,image_pair,Order.lt_one_iff,iUnion_iUnion_eq_left,
    closedCell_zero_eq_singleton,pair_subset_iff,mem_iUnion,mem_singleton_iff,exists_prop] at h
  obtain ⟨⟨v,_,hv⟩,w,_,hw⟩ := h
  exact ⟨v,w,hv.symm,hw.symm⟩

def src (e : Edge X) : Vertex X := (endpoints e).choose
def dst (e : Edge X) : Vertex X := (endpoints e).choose_spec.choose

theorem source (e : Edge X) : path e (-1) = vertex (src e) :=
  (endpoints e).choose_spec.choose_spec.1.symm
theorem target (e : Edge X) : path e 1 = vertex (dst e) :=
  (endpoints e).choose_spec.choose_spec.2.symm

def ends (e : Edge X) : Sym2 (Vertex X) := s(src e,dst e)
def IsLoop (e : Edge X) : Prop := src e = dst e

variable (X) in
def HasMultiple : Prop :=
  ∃ e f : Edge X, e ≠ f ∧ ¬ IsLoop e ∧ ends e = ends f

variable (X) in
structure Simple : Prop where
  one : OneDimensional X
  noLoop : ∀ e : Edge X, ¬ IsLoop e
  noMultiple : ¬ HasMultiple X

theorem ends_injective (h : Simple X) : Injective (ends (X := X)) := by
  intro e f hef
  by_contra hne
  exact h.noMultiple ⟨e,f,hne,h.noLoop e,hef⟩

variable (X) in
def graph : SimpleGraph (Vertex X) := SimpleGraph.fromEdgeSet (range ends)

theorem edge_adj (h : Simple X) (e : Edge X) : (graph X).Adj (src e) (dst e) :=
  (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨e,rfl⟩,h.noLoop e⟩

theorem edge_set (h : Simple X) : (graph X).edgeSet = range ends := by
  ext a
  refine Sym2.inductionOn a ?_
  intro v w
  change (graph X).Adj v w ↔ _
  rw [graph,SimpleGraph.fromEdgeSet_adj]
  refine and_iff_left_of_imp ?_
  rintro ⟨e,he⟩ rfl
  simp only [ends,Sym2.eq_iff,or_self] at he
  exact h.noLoop e (he.1.trans he.2.symm)

end ANNS.CWGraph
