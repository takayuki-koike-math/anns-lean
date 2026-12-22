module

public import ANNS.ChapterIII.FaceBall

/-! # Closed-ball charts with prescribed vertex labels -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace FaceDisk

open FaceBall Metric

variable {κ : Type} {s : Finset ι} {t : Finset κ}
    {n : ℕ}

def transfer (e : s ≃ t) (x : ι → ℝ) (i : κ) : ℝ :=
  if h : i ∈ t then x (e.symm ⟨i,h⟩).val else 0

theorem transfer_mem (e : s ≃ t) {x : ι → ℝ} (hx : x ∈ closedFace s) :
    transfer e x ∈ closedFace t := by
  refine ⟨fun i => ?_,fun i hi => by simp [transfer,hi],?_⟩
  · unfold transfer
    split
    · exact hx.1 _
    · exact le_rfl
  · rw [← Finset.sum_coe_sort,← hx.2.2,← Finset.sum_coe_sort s x]
    refine (Finset.sum_congr rfl ?_).trans (e.symm.sum_comp (fun i => x i.val))
    intro i _
    simp [transfer]

theorem transfer_inverse (e : s ≃ t) {x : ι → ℝ} (hx : x ∈ closedFace s) :
    transfer e.symm (transfer e x) = x := by
  funext i
  by_cases hi : i ∈ s
  · simp [transfer,hi]
  · simp [transfer,hi,hx.2.1 _ hi]

theorem continuous_transfer (e : s ≃ t) : Continuous (transfer e) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ t
  · simp only [transfer,dite_eq_left hi]
    exact continuous_apply _
  · simp only [transfer,dite_eq_right hi]
    exact continuous_const

def relabel (e : s ≃ t) : closedFace s ≃ₜ closedFace t where
  toFun x := ⟨_,transfer_mem e x.property⟩
  invFun x := ⟨_,transfer_mem e.symm x.property⟩
  left_inv x := Subtype.ext (transfer_inverse e x.property)
  right_inv x := Subtype.ext (transfer_inverse e.symm x.property)
  continuous_toFun := ((continuous_transfer e).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_transfer e.symm).comp continuous_subtypeVal).subtype_mk _

theorem relabel_carried (e : s ≃ t) (x : closedFace s) :
    Carried x.val s ↔ Carried (relabel e x).val t := by
  constructor
  · intro h
    refine ⟨(relabel e x).property,fun j hj => ?_⟩
    change 0 < transfer e x.val j
    rw [transfer,dite_eq_left hj]
    exact h.2 _ (e.symm ⟨j,hj⟩).property
  · intro h
    refine ⟨x.property,fun i hi => ?_⟩
    have h' : 0 < transfer e x.val (e ⟨i,hi⟩).val :=
      h.2 _ (e ⟨i,hi⟩).property
    simpa [transfer] using h'

abbrev disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1

theorem ball_to_region (n : ℕ) : ∃ e : disk n ≃ₜ region n,
    ∀ v, v.val ∈ ball 0 1 ↔ (e v).val ∈ interior (region n) := by
  obtain ⟨h,ho,hc,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_region n) (interior_nonempty n) (bounded_region n)
  rw [(closed_region n).closure_eq,← h.preimage_symm] at hc
  rw [← h.preimage_symm] at ho
  refine ⟨h.symm.subtype (fun v => show v ∈ disk n ↔ h.symm v ∈ region n from ?_),?_⟩
  · rw [disk,← hc]; rfl
  · intro v
    change v.val ∈ ball 0 1 ↔ h.symm v.val ∈ interior (region n)
    rw [← ho]; rfl

theorem exists_chart (hs : s.card = n+1) :
    ∃ e : disk n ≃ₜ closedFace s, ∀ v, v.val ∈ ball 0 1 ↔ Carried (e v).val s := by
  obtain ⟨p,hp⟩ := ball_to_region n
  let l : (Finset.univ : Finset (Fin (n+1))) ≃ s :=
    (Finset.equivFinOfCardEq (by simp : (Finset.univ : Finset (Fin (n+1))).card = n+1)).trans
      (Finset.equivFinOfCardEq hs).symm
  exact ⟨(p.trans (equivalence n)).trans (relabel l),fun v =>
    (hp v).trans ((mem_iff _).trans (relabel_carried l _))⟩

end FaceDisk
end ANNS.ChapterIII.Triangulations
