module

public import ANNS.ChapterIII.SharedSimplices

/-! # Barycentric coordinates on the join of two closed faces

The left mass is the parameter of the join. A side with zero mass
contributes no coordinates, so its auxiliary point may be chosen to be
the barycenter. Empty faces are handled separately at the endpoints.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative

variable {κ ι : Type} {s : Finset κ} {t : Finset ι}

def joinLabel (s : Finset κ) (t : Finset ι) : Finset (κ ⊕ ι) :=
  s.image Sum.inl ∪ t.image Sum.inr

def joinWeight (a : ℝ) (u : κ → ℝ) (v : ι → ℝ) : κ ⊕ ι → ℝ :=
  Sum.elim (fun i => a * u i) (fun i => (1-a) * v i)

theorem join_inl (i : κ) : Sum.inl i ∈ joinLabel s t ↔ i ∈ s := by
  simp [joinLabel,Finset.mem_image]

theorem join_inr (i : ι) : Sum.inr i ∈ joinLabel s t ↔ i ∈ t := by
  simp [joinLabel,Finset.mem_image]

theorem join_sum (s : Finset κ) (t : Finset ι) (w : κ ⊕ ι → ℝ) :
    ∑ i ∈ joinLabel s t, w i =
      (∑ i ∈ s, w (Sum.inl i)) + ∑ j ∈ t, w (Sum.inr j) := by
  have hd : Disjoint (s.image (Sum.inl : κ → κ ⊕ ι)) (t.image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k,_,h⟩ := Finset.mem_image.mp hj
    cases h
  have hl : InjOn (Sum.inl : κ → κ ⊕ ι) s := by
    intro i _ j _ h
    exact Sum.inl.inj h
  have hr : InjOn (Sum.inr : ι → κ ⊕ ι) t := by
    intro i _ j _ h
    exact Sum.inr.inj h
  rw [joinLabel,Finset.sum_union hd,Finset.sum_image hl,Finset.sum_image hr]

theorem join_mem {a : ℝ} {u : κ → ℝ} {v : ι → ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ closedFace s) (hv : v ∈ closedFace t) :
    joinWeight a u v ∈ closedFace (joinLabel s t) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|j)
    · exact mul_nonneg ha.1 (hu.1 i)
    exact mul_nonneg (sub_nonneg.mpr ha.2) (hv.1 j)
  · rintro (i|j) hn
    · change a * u i = 0
      rw [hu.2.1 i (mt (join_inl i).mpr hn),mul_zero]
    change (1-a) * v j = 0
    rw [hv.2.1 j (mt (join_inr j).mpr hn),mul_zero]
  rw [join_sum]
  change (∑ i ∈ s, a * u i) + (∑ j ∈ t, (1-a) * v j) = 1
  rw [← Finset.mul_sum,← Finset.mul_sum,hu.2.2,hv.2.2,mul_one,mul_one,add_comm,sub_add_cancel]

theorem normalize_side {p : κ → ℝ} (hs : s.Nonempty)
    (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, i ∉ s → p i = 0) :
    ∃ u : closedFace s, ∀ i, (∑ j ∈ s, p j) * u.val i = p i := by
  by_cases h : ∑ j ∈ s, p j = 0
  · refine ⟨⟨_,barycenter_mem s hs⟩,?_⟩
    intro i
    rw [h,zero_mul]
    by_cases hi : i ∈ s
    · exact le_antisymm (hp i) ((Finset.single_le_sum (f := p) (fun j _ => hp j) hi).trans_eq h)
    exact (hz i hi).symm
  have h0 : 0 ≤ ∑ j ∈ s, p j := Finset.sum_nonneg (fun j _ => hp j)
  have hu : (fun i => p i / ∑ j ∈ s, p j) ∈ closedFace s := by
    refine ⟨fun i => div_nonneg (hp i) h0,fun i hi => by simp [hz i hi],?_⟩
    rw [← Finset.sum_div,div_self h]
  exact ⟨⟨_,hu⟩,fun i => (mul_comm _ _).trans (div_mul_cancel₀ (p i) h)⟩

theorem join_surj (hs : s.Nonempty) (ht : t.Nonempty) {w : κ ⊕ ι → ℝ}
    (hw : w ∈ closedFace (joinLabel s t)) :
    ∃ (a : Icc (0 : ℝ) 1) (u : closedFace s) (v : closedFace t),
      joinWeight a.val u.val v.val = w := by
  let a := ∑ i ∈ s, w (Sum.inl i)
  let b := ∑ j ∈ t, w (Sum.inr j)
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => hw.1 (Sum.inl i))
  have hb : 0 ≤ b := Finset.sum_nonneg (fun j _ => hw.1 (Sum.inr j))
  have he : a + b = 1 := (join_sum s t w).symm.trans hw.2.2
  obtain ⟨u,hu⟩ := normalize_side (p := fun i => w (Sum.inl i)) hs
    (fun i => hw.1 (Sum.inl i)) (fun i hi => hw.2.1 (Sum.inl i) (mt (join_inl i).mp hi))
  obtain ⟨v,hv⟩ := normalize_side (p := fun j => w (Sum.inr j)) ht
    (fun j => hw.1 (Sum.inr j)) (fun j hj => hw.2.1 (Sum.inr j) (mt (join_inr j).mp hj))
  refine ⟨⟨a,ha,(le_add_of_nonneg_right hb).trans_eq he⟩,u,v,?_⟩
  funext k
  cases k with
  | inl i => exact hu i
  | inr j =>
    change (1-a) * v.val j = _
    rw [show 1-a = b by rw [← he,add_sub_cancel_left]]
    exact hv j

theorem join_left {u : κ → ℝ} (hu : u ∈ closedFace s) :
    joinWeight 1 u (0 : ι → ℝ) ∈ closedFace (joinLabel s ∅) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|j)
    · simpa [joinWeight] using hu.1 i
    simp [joinWeight]
  · rintro (i|j) hn
    · simp [joinWeight,hu.2.1 i (mt (join_inl i).mpr hn)]
    simp [joinWeight]
  rw [join_sum]
  simp [joinWeight,hu.2.2]

theorem join_left_surj {w : κ ⊕ ι → ℝ} (hw : w ∈ closedFace (joinLabel s ∅)) :
    ∃ u : closedFace s, joinWeight 1 u.val (0 : ι → ℝ) = w := by
  have hs : (∑ i ∈ s, w (Sum.inl i)) = 1 := by simpa [join_sum] using hw.2.2
  have hu : (fun i => w (Sum.inl i)) ∈ closedFace s :=
    ⟨fun i => hw.1 (Sum.inl i),fun i hi => hw.2.1 (Sum.inl i) (mt (join_inl i).mp hi),hs⟩
  refine ⟨⟨_,hu⟩,?_⟩
  funext k
  cases k with
  | inl i => exact one_mul _
  | inr j =>
    have hz := hw.2.1 (Sum.inr j) (by simp [join_inr])
    simp [joinWeight,hz]

theorem join_right {v : ι → ℝ} (hv : v ∈ closedFace t) :
    joinWeight 0 (0 : κ → ℝ) v ∈ closedFace (joinLabel ∅ t) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|j)
    · simp [joinWeight]
    simpa [joinWeight] using hv.1 j
  · rintro (i|j) hn
    · simp [joinWeight]
    simp [joinWeight,hv.2.1 j (mt (join_inr j).mpr hn)]
  rw [join_sum]
  simp [joinWeight,hv.2.2]

theorem join_right_surj {w : κ ⊕ ι → ℝ} (hw : w ∈ closedFace (joinLabel ∅ t)) :
    ∃ v : closedFace t, joinWeight 0 (0 : κ → ℝ) v.val = w := by
  have ht : (∑ j ∈ t, w (Sum.inr j)) = 1 := by simpa [join_sum] using hw.2.2
  have hv : (fun j => w (Sum.inr j)) ∈ closedFace t :=
    ⟨fun j => hw.1 (Sum.inr j),fun j hj => hw.2.1 (Sum.inr j) (mt (join_inr j).mp hj),ht⟩
  refine ⟨⟨_,hv⟩,?_⟩
  funext k
  cases k with
  | inl i =>
    have hz := hw.2.1 (Sum.inl i) (by simp [join_inl])
    simp [joinWeight,hz]
  | inr j => simp [joinWeight]

end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
