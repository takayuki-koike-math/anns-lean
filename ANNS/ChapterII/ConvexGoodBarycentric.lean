module

public import ANNS.ChapterII.ConvexGoodHomeomorph
public import ANNS.ChapterI.SimplicialGoodCover

/-! # II.3.81. A basis of neighborhoods in a barycentric realization

Keep a strict lower bound on each positive coordinate of the center.
The bounds shrink to that point: the sum of all available slack is small
and therefore every individual coordinate lies in a small interval.
No local finiteness of the complex is needed here.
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

def scale (m : ℕ) : ℝ := 1 - 1 / ((m:ℝ)+1)

theorem scale_nn (m : ℕ) : 0 ≤ scale m := by
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
  linarith [(Nat.cast_nonneg (α := ℝ) m)]

theorem scale_lt (m : ℕ) : scale m < 1 := sub_lt_self _ (by positivity)

theorem scale_tendsto : Tendsto scale atTop (𝓝 1) := by
  have h : Tendsto scale atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h

def cell (x : realization K) (m : ℕ) : Set (realization K) :=
  {y | ∀ i, 0 < x.val i → scale m * x.val i < y.val i}

theorem mem_cell (x : realization K) (m : ℕ) : x ∈ cell x m :=
  fun _ hi ↦ mul_lt_of_lt_one_left hi (scale_lt m)

theorem isOpen_cell (x : realization K) (m : ℕ) : IsOpen (cell x m) := by
  obtain ⟨s,_,h⟩ := x.property
  have e : cell x m = ⋂ i ∈ s.filter (fun i ↦ 0 < x.val i),
      {y : realization K | scale m * x.val i < y.val i} := by
    ext y
    simp only [Set.mem_iInter,Finset.mem_filter,Set.mem_ofPred_eq]
    exact ⟨fun hy i hi ↦ hy i hi.2,
      fun hy i hi ↦ hy i ⟨by_contra fun hn ↦ (ne_of_gt hi) (h.2.1 i hn),hi⟩⟩
  rw [e]
  exact (s.filter _).finite_toSet.isOpen_biInter (fun i _ ↦
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtypeVal))

theorem coordinate_bounds {x y : realization K} {m : ℕ} (hy : y ∈ cell x m) (i : ι) :
    scale m * x.val i ≤ y.val i ∧ y.val i ≤ scale m * x.val i + (1 - scale m) := by
  obtain ⟨s,_,hx⟩ := x.property
  obtain ⟨t,_,hz⟩ := y.property
  have hl (j : ι) : scale m * x.val j ≤ y.val j := by
    rcases (hx.1 j).eq_or_lt with h | h
    · rw [← h,mul_zero]
      exact hz.1 j
    · exact (hy j h).le
  let a := insert i (s ∪ t)
  have h1 : x.val ∈ closedFace a := closedFace_mono
    (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)) hx
  have h2 : y.val ∈ closedFace a := closedFace_mono
    (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)) hz
  have h := Finset.single_le_sum (f := fun j ↦ y.val j - scale m * x.val j)
    (s := a) (fun j _ ↦ sub_nonneg.mpr (hl j)) (Finset.mem_insert_self i _)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,h1.2.2,h2.2.2] at h
  exact ⟨hl i,by linarith⟩

theorem cell_basis (x : realization K) {A : Set (realization K)} (ho : IsOpen A) (ha : x ∈ A) :
    ∃ m, cell x m ⊆ A := by
  by_contra! h
  choose y hy hn using fun m ↦ Set.not_subset.mp (h m)
  have hl (i : ι) : Tendsto (fun m ↦ scale m * x.val i) atTop (𝓝 (x.val i)) := by
    simpa using scale_tendsto.mul_const (x.val i)
  have hr (i : ι) :
      Tendsto (fun m ↦ scale m * x.val i + (1 - scale m)) atTop (𝓝 (x.val i)) := by
    simpa using (hl i).add (tendsto_const_nhds (x := (1:ℝ)) |>.sub scale_tendsto)
  have ht : Tendsto y atTop (𝓝 x) := by
    apply Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hl i) (hr i)
      (fun m ↦ (coordinate_bounds (hy m) i).1) (fun m ↦ (coordinate_bounds (hy m) i).2)
  obtain ⟨m,hm⟩ := (ht.eventually (ho.eventually_mem ha)).exists
  exact hn m hm

end Barycentric

end ANNS.ChapterII.OrderedCech.TopologicalComparison
