module

public import ANNS.ChapterIII.FaceCarrier

/-! # Relabelling a simplex by the graph of a map on its vertices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

namespace GraphWeights
variable {I X : Type} {s t : Finset I} {w z : I → ℝ} {f g : I → X}

def graph (f : I → X) : I ↪ I × X := ⟨fun i => (i,f i),fun _ _ e => congrArg Prod.fst e⟩

def push (f : I → X) (w : I → ℝ) (v : I × X) : ℝ :=
  if f v.1 = v.2 then w v.1 else 0

theorem at_graph (f : I → X) (w : I → ℝ) (i : I) :
    push f w (graph f i) = w i := ite_eq_left rfl

theorem continuous_push (f : I → X) : Continuous (push f) := by
  apply continuous_pi
  intro v
  by_cases h : f v.1 = v.2
  · simp only [push,ite_eq_left h]
    exact continuous_apply _
  simp only [push,ite_eq_right h]
  exact continuous_const

theorem push_mem (f : I → X) (hw : w ∈ closedFace s) :
    push f w ∈ closedFace (s.map (graph f)) := by
  refine ⟨fun v => ?_,fun v hv => ?_,?_⟩
  · unfold push
    split
    · exact hw.1 _
    exact le_rfl
  · unfold push
    split
    next h => exact hw.2.1 _ fun hi => hv (Finset.mem_map.mpr ⟨v.1,hi,Prod.ext rfl h⟩)
    rfl
  rw [Finset.sum_map,← hw.2.2]
  exact Finset.sum_congr rfl fun i _ => at_graph _ _ i

theorem push_range (f : I → X) (s : Finset I) :
    range (fun w : closedFace s => push f w.val) = closedFace (s.map (graph f)) := by
  refine Subset.antisymm (range_subset_iff.mpr fun w => push_mem f w.property) ?_
  intro v hv
  let w := fun i => v (graph f i)
  have hw : w ∈ closedFace s := by
    refine ⟨fun _ => hv.1 _,fun i hi => hv.2.1 _ ?_,?_⟩
    · simpa only [Finset.mem_map,EmbeddingLike.apply_eq_iff_eq,exists_eq_right] using hi
    simpa only [Finset.sum_map] using hv.2.2
  refine ⟨⟨w,hw⟩,?_⟩
  funext u
  by_cases h : f u.1 = u.2
  · have e : graph f u.1 = u := Prod.ext rfl h
    exact (ite_eq_left h).trans (congrArg v e)
  have he : u ∉ s.map (graph f) := by
    intro hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    exact h rfl
  exact (ite_eq_right h).trans (hv.2.1 _ he).symm

theorem push_carried (f : I → X) (hw : Carried w s) :
    Carried (push f w) (s.map (graph f)) := by
  refine ⟨push_mem _ hw.1,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
  rw [at_graph]
  exact hw.2 i hi

theorem match_vertex (he : s.map (graph f) = t.map (graph g)) {i : I} (hi : i ∈ s) :
    i ∈ t ∧ f i = g i := by
  have hm : graph f i ∈ t.map (graph g) := he ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨j,hj,h⟩ := Finset.mem_map.mp hm
  have hji : j = i := congrArg Prod.fst h
  subst j
  exact ⟨hj,congrArg Prod.snd h.symm⟩

theorem match_support (he : s.map (graph f) = t.map (graph g)) : s = t :=
  Finset.Subset.antisymm (fun _ hi => (match_vertex he hi).1)
    (fun _ hi => (match_vertex he.symm hi).1)

theorem push_eq (hw : Carried w s) (h : ∀ i ∈ s, f i = g i) : push f w = push g w := by
  funext v
  by_cases hi : v.1 ∈ s
  · simp only [push,h _ hi]
  simp [push,hw.1.2.1 _ hi]

theorem recover (hw : Carried w s) (hz : Carried z t) (he : push f w = push g z) :
    w = z ∧ ∀ i ∈ s, f i = g i := by
  have hm := (push_carried f hw).unique (he.symm ▸ push_carried g hz)
  have hh : ∀ i ∈ s, f i = g i := fun _ hi => (match_vertex hm hi).2
  rw [push_eq hw hh] at he
  exact ⟨funext fun i => (at_graph g w i).symm.trans
    ((congrFun he (graph g i)).trans (at_graph g z i)),hh⟩

end GraphWeights
end ANNS.ChapterIII.Triangulations
