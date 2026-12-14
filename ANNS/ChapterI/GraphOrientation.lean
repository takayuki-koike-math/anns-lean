module

public import ANNS.ChapterI.GraphFinal

/-! # Transporting the unoriented edges and reversing parameters when needed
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

include h in
theorem mapped (e : Edge X) :
    ∃ f : Edge Y, ends f = s(a (src e),a (dst e)) :=
  ((SimpleGraph.fromEdgeSet_adj _).mp (a.map_adj_iff.mpr (edge_adj h e))).1

def edgeMap (h : Simple X) (a : graph X ≃g graph Y) (e : Edge X) : Edge Y := (mapped h a e).choose

theorem edge_pair (e : Edge X) : ends (edgeMap h a e) = s(a (src e),a (dst e)) :=
  (mapped h a e).choose_spec

theorem orient (e : Edge X) :
    (src (edgeMap h a e) = a (src e) ∧ dst (edgeMap h a e) = a (dst e)) ∨
      (src (edgeMap h a e) = a (dst e) ∧ dst (edgeMap h a e) = a (src e)) :=
  Sym2.eq_iff.mp (edge_pair h a e)

theorem edge_inverse (e : Edge X) :
    edgeMap k a.symm (edgeMap h a e) = e := by
  apply ends_injective h
  rw [edge_pair]
  rcases orient h a e with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rw [hu,hv,a.symm_apply_apply,a.symm_apply_apply]; rfl
  · rw [hu,hv,a.symm_apply_apply,a.symm_apply_apply]
    exact Sym2.eq_swap

def flip (h : Simple X) (a : graph X ≃g graph Y) (e : Edge X) : ℝ → ℝ :=
  if src (edgeMap h a e) = a (src e) then id else Neg.neg

theorem forward (e : Edge X) (he : src (edgeMap h a e) = a (src e)) :
    dst (edgeMap h a e) = a (dst e) :=
  (orient h a e).resolve_right (fun h' ↦ h.noLoop e (a.injective (he.symm.trans h'.1))) |>.2

theorem reverse (e : Edge X) (he : src (edgeMap h a e) ≠ a (src e)) :
    src (edgeMap h a e) = a (dst e) ∧ dst (edgeMap h a e) = a (src e) :=
  (orient h a e).resolve_left fun h' ↦ he h'.1

theorem flip_inverse (e : Edge X) (s : ℝ) :
    flip k a.symm (edgeMap h a e) (flip h a e s) = s := by
  unfold flip
  rw [edge_inverse]
  have he : src e = a.symm (src (edgeMap h a e)) ↔ src (edgeMap h a e) = a (src e) :=
    ⟨fun h' ↦ by rw [h',a.apply_symm_apply],fun h' ↦ by rw [h',a.symm_apply_apply]⟩
  simp only [he]
  split <;> simp

theorem flip_open (e : Edge X) : MapsTo (flip h a e) Interval Interval := by
  intro s hs
  unfold flip
  split
  · exact hs
  · exact ⟨neg_lt_neg hs.2,by simpa using neg_lt_neg hs.1⟩

theorem flip_closed (e : Edge X) : MapsTo (flip h a e) Segment Segment := by
  intro s hs
  unfold flip
  split
  · exact hs
  · exact ⟨neg_le_neg hs.2,by simpa using neg_le_neg hs.1⟩

theorem flip_continuous (e : Edge X) : Continuous (flip h a e) := by
  unfold flip
  split
  · exact continuous_id
  · exact continuous_neg

end ANNS.CWGraph
