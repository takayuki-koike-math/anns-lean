module

public import ANNS.ChapterIII.FaceCarrier

/-! # Inserting one point by a stellar subdivision

Give the new vertex the label `none`. On the supporting simplex a point
`x` has new coordinate `min (x i / p i)` over the nonzero coordinates
of the chosen point `p`. Subtracting this multiple of `p` leaves a zero
coordinate in that simplex, which gives a unique lift even on overlaps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Stellar

variable {s t : Finset ι} {p x : ι → ℝ} {u : Finset (Option ι)} {y : Option ι → ℝ}

def subdivision (K : PreAbstractSimplicialComplex ι) (s : Finset ι) :
    PreAbstractSimplicialComplex (Option ι) where
  faces := {u | u.Nonempty ∧ (∃ j ∈ s, some j ∉ u) ∧
    ∃ t ∈ K.faces, u ⊆ Finset.insertNone t ∧ (none ∈ u → s ⊆ t)}
  isRelLowerSet_faces := by
    rintro u ⟨hu,⟨j,hj,hju⟩,t,ht,hut,hs⟩
    exact ⟨hu,fun _ h hn => ⟨hn,⟨j,hj,fun k => hju (h k)⟩,t,ht,
      Finset.Subset.trans h hut,fun k => hs (h k)⟩⟩

def collapse (p : ι → ℝ) (y : Option ι → ℝ) (i : ι) : ℝ :=
  y (some i) + y none * p i

theorem collapses (hp : Carried p s)
    (hy : y ∈ closedFace u) (hu : u ⊆ Finset.insertNone t) (hs : none ∈ u → s ⊆ t) :
    collapse p y ∈ closedFace t := by
  have hy' := closedFace_mono hu hy
  refine ⟨fun i => add_nonneg (hy.1 _) (mul_nonneg (hy.1 _) (hp.1.1 _)),?_,?_⟩
  · intro i hi
    have hz := hy'.2.1 (some i) (by simpa only [Finset.some_mem_insertNone] using hi)
    by_cases h : none ∈ u
    · simp [collapse,hz,(closedFace_mono (hs h) hp.1).2.1 _ hi]
    · simp [collapse,hz,hy.2.1 _ h]
  · have hsum := hy'.2.2
    rw [Finset.sum_insertNone] at hsum
    simp only [collapse,Finset.sum_add_distrib,← Finset.mul_sum]
    by_cases h : none ∈ u
    · rw [(closedFace_mono (hs h) hp.1).2.2,mul_one,add_comm]
      exact hsum
    · rw [hy.2.1 _ h,zero_mul,add_zero]
      simpa only [hy.2.1 _ h,zero_add] using hsum

def height (hp : Carried p s) (x : ι → ℝ) : ℝ :=
  s.inf' hp.nonempty (fun i => x i / p i)

theorem attains (hp : Carried p s) (x : ι → ℝ) :
    ∃ i ∈ s, height hp x * p i = x i := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_inf' hp.nonempty (fun i => x i / p i)
  exact ⟨i,hi,by rw [height,e,div_mul_cancel₀ _ (hp.2 i hi).ne']⟩

theorem height_nonneg (hp : Carried p s) (hx : x ∈ closedFace t) : 0 ≤ height hp x :=
  Finset.le_inf' _ _ fun i _ => div_nonneg (hx.1 i) (hp.1.1 i)

theorem height_le (hp : Carried p s) {i : ι} (hi : i ∈ s) (x : ι → ℝ) :
    height hp x * p i ≤ x i :=
  (le_div_iff₀ (hp.2 i hi)).mp (Finset.inf'_le (fun j => x j / p j) hi)

theorem support_subset (hp : Carried p s) (hx : x ∈ closedFace t)
    (h : 0 < height hp x) : s ⊆ t := by
  intro i hi
  by_contra hn
  exact ((mul_pos h (hp.2 _ hi)).trans_le (height_le hp hi x)).ne' (hx.2.1 _ hn)

def lift (hp : Carried p s) (x : ι → ℝ) : Option ι → ℝ
  | none => height hp x
  | some i => x i - height hp x * p i

theorem lift_closed (hp : Carried p s) (hx : x ∈ closedFace t) :
    lift hp x ∈ closedFace (Finset.insertNone t) := by
  have h := height_nonneg hp hx
  refine ⟨?_,?_,?_⟩
  · rintro (_ | i)
    · exact h
    · apply sub_nonneg.mpr
      by_cases hi : i ∈ s
      · exact height_le hp hi x
      · rw [hp.1.2.1 _ hi,mul_zero]; exact hx.1 _
  · rintro (_ | i) hi
    · simp at hi
    · rw [Finset.some_mem_insertNone] at hi
      rw [lift,hx.2.1 i hi]
      rcases h.eq_or_lt with e | h'
      · rw [← e,zero_mul,sub_zero]
      · rw [(closedFace_mono (support_subset hp hx h') hp.1).2.1 _ hi,mul_zero,sub_zero]
  · simp only [Finset.sum_insertNone,lift,Finset.sum_sub_distrib,← Finset.mul_sum,hx.2.2]
    rcases h.eq_or_lt with e | h'
    · rw [← e,zero_mul,sub_zero,zero_add]
    · rw [(closedFace_mono (support_subset hp hx h') hp.1).2.2,mul_one,add_sub_cancel]

theorem lift_mem (hp : Carried p s) (hx : x ∈ realization K) :
    lift hp x ∈ realization (subdivision K s) := by
  obtain ⟨t,ht,hx⟩ := hx
  obtain ⟨u,hu,hc⟩ := carrier_exists (lift_closed hp hx)
  obtain ⟨i,hi,he⟩ := attains hp x
  refine ⟨u,⟨hc.nonempty,⟨i,hi,?_⟩,t,ht,hu,fun hn => support_subset hp hx (hc.2 _ hn)⟩,hc.1⟩
  exact fun h => (hc.2 _ h).ne' (by rw [lift,he,sub_self])

theorem collapse_mem (hp : Carried p s) (hy : y ∈ realization (subdivision K s)) :
    collapse p y ∈ realization K := by
  obtain ⟨u,⟨_,_,t,ht,hu,hs⟩,hy⟩ := hy
  exact ⟨t,ht,collapses hp hy hu hs⟩

theorem lift_collapse (hp : Carried p s) (hy : y ∈ realization (subdivision K s)) :
    lift hp (collapse p y) = y := by
  obtain ⟨u,⟨_,⟨j,hj,hju⟩,_⟩,hy⟩ := hy
  have h : height hp (collapse p y) = y none := by
    apply le_antisymm
    · apply le_of_mul_le_mul_right _ (hp.2 _ hj)
      have hb := height_le hp hj (collapse p y)
      simpa only [collapse,hy.2.1 _ hju,zero_add] using hb
    · apply Finset.le_inf'
      intro i hi
      exact (le_div_iff₀ (hp.2 _ hi)).mpr (le_add_of_nonneg_left (hy.1 _))
  funext i
  cases i with
  | none => exact h
  | some i => rw [lift,h,collapse,add_sub_cancel_right]

theorem collapse_lift (hp : Carried p s) (x : ι → ℝ) :
    collapse p (lift hp x) = x := by
  funext i
  rw [collapse,lift,lift,sub_add_cancel]

end Stellar

end ANNS.ChapterIII.Triangulations
