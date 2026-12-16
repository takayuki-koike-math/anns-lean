module

public import ANNS.ChapterII.ConvexGoodBarycentric

/-! # II.3.81. Intersections of the barycentric neighborhoods are star-convex

Given a witness, discard coordinates not forced to be positive and normalize
the remaining mass. The resulting point still satisfies all strict lower bounds.
It belongs to every closed face containing a point of the intersection.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.Integral

universe u v

variable {X Y : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {n : ℕ}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

open ANNS.SimplicialStars Topology Filter
open scoped Classical

namespace Barycentric

variable {K : PreAbstractSimplicialComplex ι}

variable {J : Type v} (x : J → realization K) (m : J → ℕ)

def region : Set (ι → ℝ) :=
  {z | z ∈ realization K ∧ ∀ j i, 0 < (x j).val i → scale (m j) * (x j).val i < z i}

theorem region_pos {z : ι → ℝ} (hz : z ∈ region x m)
    {i : ι} (hi : ∃ j, 0 < (x j).val i) : 0 < z i := by
  obtain ⟨j,hj⟩ := hi
  exact lt_of_le_of_lt (mul_nonneg (scale_nn (m j)) hj.le) (hz.2 j i hj)

theorem positive_vertex (z : realization K) : ∃ i, 0 < z.val i := by
  obtain ⟨s,_,hs⟩ := z.property
  by_contra! h
  have hz : ∑ i ∈ s, z.val i = 0 :=
    Finset.sum_eq_zero (fun i _ ↦ le_antisymm (h i) (hs.1 i))
  exact zero_ne_one (hz.symm.trans hs.2.2)

theorem region_contraction [Nonempty J] (hne : (region x m).Nonempty) :
    ∃ p ∈ region x m, StarConvex ℝ p (region x m) := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨s,hs,hys⟩ := hy.1
  let A := s.filter (fun i ↦ ∃ j, 0 < (x j).val i)
  have memA (i : ι) : i ∈ A ↔ ∃ j, 0 < (x j).val i := by
    rw [Finset.mem_filter]
    exact ⟨And.right,fun hi ↦ ⟨by_contra fun ht ↦ (ne_of_gt (region_pos x m hy hi))
      (hys.2.1 i ht),hi⟩⟩
  have ha : A ⊆ s := Finset.filter_subset _ _
  have hn : A.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨i,hi⟩ := positive_vertex (x j)
    exact ⟨i,(memA i).mpr ⟨j,hi⟩⟩
  let c := ∑ i ∈ A, y i
  have hc : 0 < c := Finset.sum_pos
    (fun i hi ↦ region_pos x m hy ((memA i).mp hi)) hn
  have hc' : c ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg ha
    (fun i _ _ ↦ hys.1 i)).trans_eq hys.2.2
  let p : ι → ℝ := fun i ↦ if i ∈ A then y i / c else 0
  have hp : p ∈ closedFace A := by
    refine ⟨fun i ↦ ?_,fun i hi ↦ by simp [p,hi],?_⟩
    · dsimp [p]
      split
      · exact div_nonneg (hys.1 i) hc.le
      · exact le_rfl
    · calc
        ∑ i ∈ A, p i = ∑ i ∈ A, y i / c :=
          Finset.sum_congr rfl (fun i hi ↦ ite_eq_left hi)
        _ = 1 := by rw [← Finset.sum_div]; exact div_self hc.ne'
  have hp' : p ∈ region x m := by
    refine ⟨⟨s,hs,closedFace_mono ha hp⟩,?_⟩
    intro j i hi
    have hia := (memA i).mpr ⟨j,hi⟩
    change _ < if i ∈ A then y i / c else 0
    rw [ite_eq_left hia]
    exact (hy.2 j i hi).trans_le (le_div_iff₀ hc |>.mpr
      (mul_le_of_le_one_right (hys.1 i) hc'))
  refine ⟨p,hp',?_⟩
  intro z hz a b ha' hb hab
  obtain ⟨t,ht,hzt⟩ := hz.1
  have hAt : A ⊆ t := fun i hi ↦ by_contra fun h ↦
    (ne_of_gt (region_pos x m hz ((memA i).mp hi))) (hzt.2.1 i h)
  refine ⟨⟨t,ht,convex_closedFace t (closedFace_mono hAt hp) hzt ha' hb hab⟩,?_⟩
  intro j i hi
  exact convex_Ioi (scale (m j) * (x j).val i) (hp'.2 j i hi) (hz.2 j i hi) ha' hb hab

theorem intersection_contractible [Nonempty J] (h : (⋂ j, cell (x j) (m j)).Nonempty) :
    ContractibleSpace (⋂ j, cell (x j) (m j)) := by
  have he : Subtype.val '' (⋂ j, cell (x j) (m j)) = region x m := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,fun j ↦ Set.mem_iInter.mp hy j⟩
    · intro hz
      exact ⟨⟨z,hz.1⟩,Set.mem_iInter.mpr (fun j ↦ hz.2 j),rfl⟩
  apply (Topology.IsEmbedding.subtypeVal.homeomorphImage _).contractibleSpace_iff.mpr
  rw [he]
  have hn := h.image Subtype.val
  rw [he] at hn
  obtain ⟨_,_,hs⟩ := region_contraction x m hn
  exact hs.contractibleSpace hn

end Barycentric

end ANNS.ChapterII.OrderedCech.TopologicalComparison
