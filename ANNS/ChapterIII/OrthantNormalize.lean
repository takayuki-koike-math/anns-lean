module

public import ANNS.ChapterIII.OrthantSurjection

/-! # Normalization and its inverse -/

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


def Live (D : Set ι) (x : ι → ℝ) : Prop := ∃ i ∉ D, 0 < x i

variable [LinearOrder ι] {s u : Finset (Label ι)} {w z : Label ι → ℝ}

def total (D : Set ι) (t : Finset ι) (s : Finset (Label ι)) (w : Label ι → ℝ) :=
  ∑ i ∈ t, raw D s w i

def project (D : Set ι) (t : Finset ι) (s : Finset (Label ι)) (w : Label ι → ℝ) (i : ι) :=
  raw D s w i / total D t s w

theorem total_mono (D : Set ι) (ha : Above t s) (hw : w ∈ closedFace s) (hr : t ⊆ r) :
    total D t s w = total D r s w :=
  Finset.sum_subset hr (fun _ _ hi => raw_off D ha hw _ hi)

theorem total_pos (hs : Valid D s) (ha : Above t s) (hw : w ∈ closedFace s) :
    0 < total D t s w :=
  zero_lt_one.trans_le ((raw_one hs ha hw).symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => raw_nonneg D hw _)))

theorem raw_le (D : Set ι) (ha : Above t s) (hw : w ∈ closedFace s) (i : ι) :
    raw D s w i ≤ total D t s w := by
  by_cases hi : i ∈ t
  · exact Finset.single_le_sum (fun j _ => raw_nonneg D hw j) hi
  rw [raw_off D ha hw _ hi]
  exact Finset.sum_nonneg (fun _ _ => raw_nonneg D hw _)

theorem raw_le_one (hs : Valid D s) (ha : Above t s) (hw : w ∈ closedFace s)
    {i : ι} (hi : i ∉ D) : raw D s w i ≤ 1 := by
  by_cases h : i ∈ t
  · exact (Finset.single_le_sum (fun j _ => raw_nonneg D hw j)
      (show i ∈ outside t D from Finset.mem_filter.mpr ⟨h,hi⟩)).trans_eq (raw_one hs ha hw)
  rw [raw_off D ha hw _ h]
  exact zero_le_one

theorem project_mem (hs : Valid D s) (ha : Above t s) (hw : w ∈ closedFace s) :
    project D t s w ∈ closedFace t := by
  have hp := total_pos hs ha hw
  refine ⟨fun i => div_nonneg (raw_nonneg D hw i) hp.le,fun i hi => ?_,?_⟩
  · rw [project,raw_off D ha hw _ hi,zero_div]
  unfold project
  rw [← Finset.sum_div]
  exact div_self hp.ne'

theorem project_live (hs : Valid D s) (ha : Above t s) (hw : w ∈ closedFace s) :
    Live D (project D t s w) := by
  by_contra hn
  have hz : ∀ i ∈ outside t D, raw D s w i = 0 := by
    intro i hi
    exact le_antisymm (not_lt.mp fun hp => hn
      ⟨i,(Finset.mem_filter.mp hi).2,div_pos hp (total_pos hs ha hw)⟩) (raw_nonneg D hw i)
  exact one_ne_zero ((raw_one hs ha hw).symm.trans (Finset.sum_eq_zero hz))

theorem project_continuous (hs : Valid D s) (ha : Above t s) :
    Continuous (fun w : closedFace s => project D t s w.val) := by
  have h (i : ι) := ((continuous_apply i).comp (raw_continuous D s)).comp
    (continuous_subtypeVal (p := fun x => x ∈ closedFace s))
  exact continuous_pi (fun i => (h i).div (continuous_finsetSum _ (fun j _ => h j))
    (fun w => (total_pos hs ha w.property).ne'))

theorem projected_unique (hs : Valid D s) (hu : Valid D u) (ha : Above t s) (hb : Above r u)
    (hw : w ∈ closedFace s) (hz : z ∈ closedFace u) :
    project D t s w = project D r u z ↔ w = z := by
  have h₁ := total_mono D ha hw (r := t ∪ r) Finset.subset_union_left
  have h₂ := total_mono D hb hz (r := t ∪ r) Finset.subset_union_right
  constructor
  · intro he
    have hn := congrArg (fun y : ι → ℝ => ∑ i ∈ outside (t ∪ r) D, y i) he
    change (∑ i ∈ outside (t ∪ r) D, project D t s w i) =
      ∑ i ∈ outside (t ∪ r) D, project D r u z i at hn
    unfold project at hn
    rw [← Finset.sum_div,← Finset.sum_div,raw_one hs (ha.mono Finset.subset_union_left) hw,
      raw_one hu (hb.mono Finset.subset_union_right) hz,one_div,one_div,inv_inj] at hn
    apply raw_unique hs hu hw hz
    funext i
    have hi := congrFun he i
    rw [project,project,hn] at hi
    exact (div_left_inj₀ (total_pos hu hb hz).ne').mp hi
  rintro rfl
  obtain ⟨v,hl,hv⟩ := carrier_exists hw
  have he := (raw_subset D hl hv.1).symm.trans (raw_subset D (hv.mono hz) hv.1)
  funext i
  rw [project,project,h₁,h₂]
  simp only [total,he]

theorem project_surjective (hx : x ∈ closedFace t) (hl : Live D x) :
    ∃ s w, Valid D s ∧ Above t s ∧ w ∈ closedFace s ∧ project D t s w = x := by
  let c := ∑ i ∈ outside t D, x i
  obtain ⟨i,hi,hp⟩ := hl
  have hc : 0 < c := Finset.sum_pos' (fun i _ => hx.1 i)
    ⟨i,Finset.mem_filter.mpr ⟨by_contra fun h => hp.ne' (hx.2.1 i h),hi⟩,hp⟩
  let y (i : ι) := x i / c
  have he : ∑ i ∈ outside t D, y i = 1 := by
    unfold y
    rw [← Finset.sum_div]
    exact div_self hc.ne'
  obtain ⟨s,w,hs,ha,hw,he⟩ := raw_surjective (t := t) (x := y)
    (fun j => div_nonneg (hx.1 j) hc.le) (fun j hj => by simp [y,hx.2.1 j hj]) he
  refine ⟨s,w,hs,ha,hw,?_⟩
  funext i
  rw [project,total,he]
  unfold y
  rw [← Finset.sum_div,hx.2.2,div_div_div_cancel_right₀ hc.ne',div_one]

end Orthant
end ANNS.ChapterIII.Triangulations
