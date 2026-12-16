module

public import ANNS.ChapterII.FaceNeighborhoodDomain

/-! # ANNS II.3.117. The projection lands in a specified face and in every closed simplex containing x. -/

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

theorem normalized_mem (hx : x ∈ domain K Δ) (h : ∀ i ∉ s, cut Δ x i = 0) :
    normalized Δ x ∈ closedFace s := by
  change 0 < mass Δ x at hx
  refine ⟨fun i ↦ div_nonneg (cut_nonneg Δ x i) hx.le,fun i hi ↦ ?_,?_⟩
  · rw [normalized,h i hi,zero_div]
  · simp only [normalized,← Finset.sum_div,← mass_eq Δ h,div_self hx.ne']

theorem same_face (hx : x ∈ domain K Δ) (hs : x.val ∈ closedFace s) :
    normalized Δ x ∈ closedFace s :=
  normalized_mem Δ hx (cut_zero Δ hs)

def center (x : domain K Δ) : realization K := by
  refine ⟨normalized Δ x.val,?_⟩
  obtain ⟨s,hs,he⟩ := x.val.property
  exact ⟨s,hs,same_face Δ x.property he⟩

theorem continuous_center : Continuous (center (K := K) Δ) :=
  (continuous_normalized Δ).subtype_mk _

theorem center_mem (x : domain K Δ) : center Δ x ∈ carrier K Δ := by
  obtain ⟨_,s,hs,ht⟩ := fits Δ x.val
  have hg : (center Δ x).val ∈ closedFace s := normalized_mem Δ x.property
    (fun i hi ↦ max_eq_right (sub_nonpos.mpr (ht i hi)))
  rcases hs with rfl|hs
  · have hn := hg.2.2
    simp at hn
  · exact ⟨s,hs,hg⟩

theorem center_fixed (x : domain K Δ) (hx : x.val ∈ carrier K Δ) : center Δ x = x.val := by
  apply Subtype.ext
  funext i
  change normalized Δ x.val i = _
  rw [normalized,cut_fixed Δ hx,mass_fixed Δ hx,div_one]

theorem height_zero_iff : height Δ x = 0 ↔ x ∈ carrier K Δ := by
  refine ⟨fun h ↦ ?_,height_zero Δ⟩
  obtain ⟨_,s,hs,he⟩ := fits Δ x
  have hz (i : ι) (hi : i ∉ s) := le_antisymm ((he i hi).trans h.le) (nonneg x i)
  obtain ⟨t,_,ht⟩ := x.property
  have hst : ∑ i ∈ s, x.val i = 1 :=
    (Finset.sum_subset (show s ⊆ s ∪ t from Finset.subset_union_left)
      (fun i _ hi ↦ hz i hi)).trans
        (closedFace_mono (t := s ∪ t) Finset.subset_union_right ht).2.2
  rcases hs with rfl|hs
  · simp at hst
  · exact ⟨s,hs,nonneg x,hz,hst⟩

theorem isClosed_carrier : IsClosed (carrier K Δ) := by
  have e : carrier K Δ = {x | height Δ x = 0} := Set.ext fun _ ↦ (height_zero_iff Δ).symm
  rw [e]
  exact isClosed_eq (continuous_height Δ) continuous_const

end ANNS.ChapterII.FaceNeighborhood
