module

public import ANNS.ChapterIII.WeierstrassJunction

/-! # Positive levels of barycentric coordinates determine the entire flag -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Nested

variable {ι X : Type} [TopologicalSpace X] {T : Triangulation X ι}
    {V : Triangulation X (Finset ι)} {σ : Finset (Finset ι)} {s : Finset ι}
    {w : Finset ι → ℝ} {i j : ι}

theorem mean_mono (h : Chain σ) (hw : Carried w σ)
    (hi : ∀ t ∈ σ, i ∈ t → j ∈ t) : mean σ w i ≤ mean σ w j := by
  apply Finset.sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (hw.1.1 _)
  by_cases hit : i ∈ t
  · simp [barycenter,hit,hi t ht hit]
  simpa [barycenter,hit] using (barycenter_mem t (h.ne t ht)).1 j

theorem mean_strict (h : Chain σ) (hw : Carried w σ) (hs : s ∈ σ) (hi : i ∈ s) (hj : j ∉ s) :
    mean σ w j < mean σ w i := by
  apply Finset.sum_lt_sum
  · intro t ht
    apply mul_le_mul_of_nonneg_left _ (hw.1.1 _)
    by_cases hjt : j ∈ t
    · have hit := ((h.cmp t ht s hs).resolve_left (fun a => hj (a hjt))) hi
      simp [barycenter,hjt,hit]
    simpa [barycenter,hjt] using (barycenter_mem t (h.ne t ht)).1 i
  have hp := mul_pos (hw.2 s hs) (barycenter_pos (h.ne s hs) hi)
  exact ⟨s,hs,by simpa [barycenter,hj] using hp⟩

theorem flag_level (h : Chain σ) (hw : Carried w σ) (hs : s.Nonempty) :
    s ∈ σ ↔ (∀ i ∈ s, 0 < mean σ w i) ∧ ∀ i ∈ s, ∀ j ∉ s, mean σ w j < mean σ w i := by
  constructor
  · exact fun he => ⟨fun _ hi => mass_positive h hw.2 he hi,
      fun _ hi _ hj => mean_strict h hw he hi hj⟩
  rintro ⟨hp,hl⟩
  obtain ⟨i,hi,hm⟩ := s.exists_min_image (mean σ w) hs
  have hn : (σ.filter (fun t => i ∈ t)).Nonempty := by
    by_contra he
    have e : mean σ w i = 0 := Finset.sum_eq_zero fun t ht => by
      have hv : i ∉ t := fun hit => he ⟨t,Finset.mem_filter.mpr ⟨ht,hit⟩⟩
      simp [barycenter,hv]
    exact (hp i hi).ne' e
  obtain ⟨t,ht,hm'⟩ := (σ.filter (fun t => i ∈ t)).exists_min_image Finset.card hn
  obtain ⟨ht,hit⟩ := Finset.mem_filter.mp ht
  have he : s = t := by
    apply Finset.Subset.antisymm
    · intro j hj
      by_contra hjt
      exact (mean_strict h hw ht hit hjt).not_ge (hm j hj)
    intro j hj
    by_contra hjs
    apply (hl i hi j hjs).not_ge
    exact mean_mono h hw (fun u hu hiu =>
      h.sub ht hu (hm' u (Finset.mem_filter.mpr ⟨hu,hiu⟩)) hj)
  rwa [he]

def SameOrder (T : Triangulation X ι) (x y : X) : Prop :=
  (∀ i, 0 < (T.homeomorph x).val i ↔ 0 < (T.homeomorph y).val i) ∧
    ∀ j i, (T.homeomorph x).val j < (T.homeomorph x).val i ↔
      (T.homeomorph y).val j < (T.homeomorph y).val i

theorem SameOrder.subdivision {x y : X} (h : SameOrder T x y) (hv : Subdivides T V) :
    Shared V x y := by
  obtain ⟨a,_,ha⟩ := exists_face (V.homeomorph x).property
  obtain ⟨b,_,hb⟩ := exists_face (V.homeomorph y).property
  obtain ⟨ca,ea⟩ := hv x a ha
  obtain ⟨cb,eb⟩ := hv y b hb
  have he : a = b := by
    ext s
    by_cases hs : s.Nonempty
    · rw [flag_level ca ha hs,flag_level cb hb hs,ea,eb]
      exact and_congr (forall_congr' fun i => forall_congr' fun _ => h.1 i)
        (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
          forall_congr' fun _ => h.2 j i)
    exact iff_of_false (mt (ca.ne s) hs) (mt (cb.ne s) hs)
  exact ⟨a,ha,he.symm ▸ hb⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
