module

public import ANNS.ChapterIII.NestedPanels
public import ANNS.ChapterIII.PanelFiniteness

/-! # Relabeling simplices by maps injective on each simplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Descent

open CWBridge
variable {κ : Type} {s t : Finset ι} {x y : ι → ℝ} {f : ι → κ}


def push (f : ι → κ) (s : Finset ι) (x : ι → ℝ) (j : κ) : ℝ :=
  ∑ i ∈ s, if f i = j then x i else 0

theorem push_continuous (f : ι → κ) (s : Finset ι) : Continuous (push f s) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  by_cases h : f i = j
  · simp only [ite_eq_left h]
    exact continuous_apply i
  simp only [ite_eq_right h]
  exact continuous_const

theorem push_value (hf : InjOn f s) {i : ι} (hi : i ∈ s) :
    push f s x (f i) = x i := by
  unfold push
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact ite_eq_left rfl
  intro a ha hn
  exact ite_eq_right fun e => hn (hf ha hi e)

theorem push_off {j : κ} (hj : j ∉ s.image f) : push f s x j = 0 :=
  Finset.sum_eq_zero (fun i hi => ite_eq_right fun e => hj (Finset.mem_image.mpr ⟨i,hi,e⟩))

theorem push_subset (hf : s ⊆ t) (hx : x ∈ closedFace s) :
    push f s x = push f t x := by
  funext j
  exact Finset.sum_subset hf (fun i _ hi => by simp [hx.2.1 _ hi])

theorem push_mem (hf : InjOn f s) (hx : x ∈ closedFace s) :
    push f s x ∈ closedFace (s.image f) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => ite_nonneg (hx.1 i) le_rfl,
    fun _ h => push_off h,?_⟩
  rw [Finset.sum_image hf,← hx.2.2]
  exact Finset.sum_congr rfl (fun _ h => push_value hf h)

theorem push_carried (hf : InjOn f s) (hx : Carried x s) :
    Carried (push f s x) (s.image f) := by
  refine ⟨push_mem hf hx.1,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  rw [push_value hf hi]
  exact hx.2 _ hi

theorem push_range (hf : InjOn f s) :
    range (fun x : closedFace s => push f s x.val) = closedFace (s.image f) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact push_mem hf x.property
  intro hy
  let x := fun i => if i ∈ s then y (f i) else 0
  have hx : x ∈ closedFace s := by
    refine ⟨fun i => ite_nonneg (hy.1 _) le_rfl,fun i hi => ite_eq_right hi,?_⟩
    rw [← hy.2.2,Finset.sum_image hf]
    exact Finset.sum_congr rfl fun _ hi => ite_eq_left hi
  refine ⟨⟨x,hx⟩,?_⟩
  funext j
  by_cases hj : j ∈ s.image f
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (push_value hf hi).trans (show x i = y (f i) from ite_eq_left hi)
  exact (push_off hj).trans (hy.2.1 _ hj).symm

end Descent
end ANNS.ChapterIII.Triangulations
