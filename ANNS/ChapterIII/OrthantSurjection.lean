module

public import ANNS.ChapterIII.OrthantCoordinates

/-! # Realizing normalized coordinates by a chain in the orthant -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Orthant

open Prism

variable {D : Set ι} {t r : Finset ι} {x y : ι → ℝ}


variable [LinearOrder ι] {s u : Finset (Label ι)} {w z : Label ι → ℝ}

theorem projected_height (s : Finset (Label ι)) (w : Label ι → ℝ)
    (i : ι) (B : Finset ℕ) (hB : projected s (some i) ⊆ B) :
    Intervals.height (level i) s w = Intervals.height id B (marginal s w (some i)) := by
  unfold Intervals.height marginal
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := B)]
  apply Finset.sum_congr rfl
  intro v hv
  symm
  rw [Finset.sum_eq_single_of_mem (level i v) (hB (Finset.mem_image_of_mem _ hv))]
  · simp [level]
  intro a _ ha
  rw [ite_eq_right (show v (some i) ≠ a from Ne.symm ha),zero_mul]

theorem raw_surjective (hx : ∀ i, 0 ≤ x i) (ho : ∀ i ∉ t, x i = 0)
    (he : ∑ i ∈ outside t D, x i = 1) :
    ∃ s w, Valid D s ∧ Above t s ∧ w ∈ closedFace s ∧ raw D s w = x := by
  let f (i : ι) := if i ∈ D then 0 else x i
  have hf : f ∈ closedFace (outside t D) := by
    refine ⟨fun i => ite_nonneg le_rfl (hx i),?_,?_⟩
    · intro i hi
      by_cases h : i ∈ D
      · exact ite_eq_left h
      rw [show f i = x i from ite_eq_right h]
      exact ho i (fun h' => hi (Finset.mem_filter.mpr ⟨h',h⟩))
    exact (Finset.sum_congr rfl fun i hi => show f i = x i from
      ite_eq_right (Finset.mem_filter.mp hi).2).trans he
  obtain ⟨A,ha,hf'⟩ := carrier_exists hf
  let r (i : ι) := if i ∈ D then x i else 0
  have hr (i : ι) : 0 ≤ r i := ite_nonneg (hx i) le_rfl
  choose B p hb hheight hwidth hzero using fun i => Intervals.realization (hr i)
  let S : ∀ j, Finset (Factor ι j)
    | none => A
    | some i => B i
  let P : ∀ j, Factor ι j → ℝ
    | none => f
    | some i => p i
  have hc : ∀ j, Carried (P j) (S j) := by
    rintro (_|i)
    · exact hf'
    exact hb i
  let K := insert none (t.image some)
  have hK : ∀ j ∉ K, (S j).card ≤ 1 := by
    rintro (_|i) hj
    · exact False.elim (hj (Finset.mem_insert_self ..))
    have hi : i ∉ t := fun h => hj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
    change (B i).card ≤ 1
    rw [hzero i (by simp [r,ho i hi]),Finset.card_singleton]
  obtain ⟨s,w,hs,hsub,hw,hp⟩ := exists_sparse_chain hc (K := K)
    ⟨_,Finset.mem_insert_self ..⟩ hK
  have ha' (v : Label ι) (hv : v ∈ s) : base v ∈ t ∧ base v ∉ D :=
    Finset.mem_filter.mp (ha (hsub none (Finset.mem_image_of_mem _ hv)))
  have hb' (v : Label ι) (hv : v ∈ s) (i : ι) : level i v ∈ B i :=
    hsub (some i) (Finset.mem_image_of_mem _ hv)
  have hz (v : Label ι) (hv : v ∈ s) (i : ι) (hi : r i = 0) : level i v = 0 := by
    have h := hb' v hv i
    rw [hzero _ hi,Finset.mem_singleton] at h
    exact h
  refine ⟨s,w,⟨hs,fun _ hv => (ha' _ hv).2,fun _ hv i hi => hz _ hv i (ite_eq_right hi),
    fun i v hv u hu => hwidth i _ (hb' v hv i) _ (hb' u hu i)⟩,
    ⟨fun _ hv => (ha' _ hv).1,fun _ hv i hi => hz _ hv i (by simp [r,ho i hi])⟩,hw,?_⟩
  funext i
  by_cases hi : i ∈ D
  · rw [raw,ite_eq_left hi,projected_height s w i (B i) (hsub (some i)),hp]
    exact (hheight i).trans (ite_eq_left hi)
  rw [raw,ite_eq_right hi,hp]
  exact ite_eq_right hi

end Orthant
end ANNS.ChapterIII.Triangulations
