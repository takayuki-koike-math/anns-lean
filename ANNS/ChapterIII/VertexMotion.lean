module

public import ANNS.ChapterIII.LabelDescent

/-! # Permuting vertex labels before and after barycentric subdivision -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Motion

open Nested
variable {κ : Type} {s t : Finset ι} {x y : ι → ℝ}
    {σ τ : Finset (Finset ι)} {w z : Finset ι → ℝ}


def move (e : ι ≃ κ) (x : ι → ℝ) : κ → ℝ := x ∘ e.symm

theorem move_at (e : ι ≃ κ) (x : ι → ℝ) (i : ι) : move e x (e i) = x i := by
  simp [move]

theorem move_closed (e : ι ≃ κ) (hx : x ∈ closedFace s) :
    move e x ∈ closedFace (s.map e.toEmbedding) := by
  refine ⟨fun _ => hx.1 _,?_,?_⟩
  · intro j hj
    exact hx.2.1 _ fun h => hj (Finset.mem_map.mpr ⟨_,h,e.apply_symm_apply j⟩)
  rw [Finset.sum_map,← hx.2.2]
  exact Finset.sum_congr rfl fun i _ => move_at e x i

theorem move_carried (e : ι ≃ κ) (hx : Carried x s) :
    Carried (move e x) (s.map e.toEmbedding) := by
  refine ⟨move_closed e hx.1,?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  exact (hx.2 _ hi).trans_eq (move_at e x i).symm

abbrev lift (e : ι ≃ κ) := e.finsetCongr

theorem lift_sub (e : ι ≃ κ) (h : s ⊆ t) : lift e s ⊆ lift e t :=
  Finset.map_subset_map.mpr h

theorem lift_mem (e : ι ≃ κ) (s : Finset ι) (i : ι) : e i ∈ lift e s ↔ i ∈ s := by
  rw [lift,Equiv.finsetCongr_apply,Finset.mem_map_equiv,Equiv.symm_apply_apply]

theorem lift_card (e : ι ≃ κ) (s : Finset ι) : (lift e s).card = s.card := Finset.card_map _

theorem lift_chain (e : ι ≃ κ) (h : Chain σ) : Chain (lift (lift e) σ) := by
  constructor
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp ht
    exact (h.ne _ hs).map
  intro a ha b hb
  obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hb
  exact (h.cmp _ hs _ ht).imp (lift_sub e) (lift_sub e)

theorem barycenter_lift (e : ι ≃ κ) (s : Finset ι) (i : ι) :
    barycenter (lift e s) (e i) = barycenter s i := by simp [barycenter]

theorem mean_move (e : ι ≃ κ) (σ : Finset (Finset ι)) (w : Finset ι → ℝ) :
    mean (lift (lift e) σ) (move (lift e) w) = move e (mean σ w) := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [move_at]
  unfold mean
  rw [Equiv.finsetCongr_apply,Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => congrArg₂ (· * ·)
    (move_at (lift e) w s) (barycenter_lift e s i)

end Motion
end ANNS.ChapterIII.Triangulations
