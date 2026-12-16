module

public import ANNS.ChapterII.FaceNeighborhoodThreshold

/-! # ANNS II.3.117. Cut off the low coordinates and bound the resulting mass by finite sums. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}

def cut (x : realization K) (i : ι) := max (x.val i - height Δ x) 0

def mass (x : realization K) : ℝ := ∑ᶠ i, cut Δ x i

theorem cut_nonneg (x : realization K) (i : ι) : 0 ≤ cut Δ x i := le_max_right _ _

theorem cut_le (x : realization K) (i : ι) : cut Δ x i ≤ x.val i :=
  max_le (sub_le_self _ (height_nonneg _ _)) (nonneg _ _)

theorem cut_zero (hx : x.val ∈ closedFace s) (i : ι) (hi : i ∉ s) : cut Δ x i = 0 :=
  le_antisymm ((cut_le Δ x i).trans (hx.2.1 i hi).le) (cut_nonneg _ _ _)

theorem mass_eq (h : ∀ i ∉ s, cut Δ x i = 0) : mass Δ x = ∑ i ∈ s, cut Δ x i :=
  finsum_eq_sum_of_support_subset _ (fun i hi ↦ by_contra fun hn ↦ hi (h i hn))

theorem mass_face (hx : x.val ∈ closedFace s) : mass Δ x = ∑ i ∈ s, cut Δ x i :=
  mass_eq Δ (cut_zero Δ hx)

theorem mass_bounds (s : Finset ι) (x : realization K) :
    (∑ i ∈ s, cut Δ x i) ≤ mass Δ x ∧
    mass Δ x ≤ (∑ i ∈ s, cut Δ x i) + (1 - ∑ i ∈ s, x.val i) := by
  obtain ⟨t,_,ht⟩ := x.property
  have h := closedFace_mono (t := s ∪ t) Finset.subset_union_right ht
  have l : s ⊆ s ∪ t := Finset.subset_union_left
  rw [mass_face Δ h]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg l (fun i _ _ ↦ cut_nonneg Δ x i),?_⟩
  have e := Finset.sum_sdiff (f := x.val) l
  rw [h.2.2] at e
  rw [← Finset.sum_sdiff l]
  linarith [Finset.sum_le_sum (s := (s ∪ t) \ s) (fun i _ ↦ cut_le Δ x i)]

theorem cut_fixed (h : x ∈ carrier K Δ) (i : ι) : cut Δ x i = x.val i := by
  rw [cut,height_zero Δ h,sub_zero,max_eq_left (nonneg x i)]

theorem mass_fixed (h : x ∈ carrier K Δ) : mass Δ x = 1 := by
  obtain ⟨s,_,hs⟩ := x.property
  rw [mass_face Δ hs]
  simp_rw [cut_fixed Δ h]
  exact hs.2.2

end ANNS.ChapterII.FaceNeighborhood
