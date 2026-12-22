module

public import ANNS.ChapterIII.FaceCarrier

/-! # Barycentric coordinates on a product of simplices

Vertices of a product are tuples. Projection to a factor adds the
weights on the corresponding fiber. Each simplex in the subdivision
will be supported on an increasing chain of tuples.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.Prism

variable {J : Type} {ι : J → Type} [∀ j, LinearOrder (ι j)]
    {s t : Finset (∀ j, ι j)} {w z : (∀ j, ι j) → ℝ}


def Sorted (s : Finset (∀ j, ι j)) : Prop :=
  ∀ v ∈ s, ∀ u ∈ s, v ≤ u ∨ u ≤ v

def marginal (s : Finset (∀ j, ι j)) (w : (∀ j, ι j) → ℝ) (j : J) (a : ι j) : ℝ :=
  ∑ v ∈ s, if v j = a then w v else 0

def projected (s : Finset (∀ j, ι j)) (j : J) : Finset (ι j) := s.image (fun v => v j)

theorem projected_mono {j : J} (h : s ⊆ t) : projected s j ⊆ projected t j :=
  Finset.image_mono _ h

theorem marginal_subset (hs : s ⊆ t) (hz : ∀ v, v ∉ s → w v = 0) :
    marginal s w = marginal t w := by
  funext j a
  apply Finset.sum_subset hs
  intro v _ hv
  simp [hz v hv]

theorem marginal_face (hw : w ∈ closedFace s) (j : J) :
    marginal s w j ∈ closedFace (projected s j) := by
  refine ⟨fun a => Finset.sum_nonneg fun v _ => ite_nonneg (hw.1 v) le_rfl,?_,?_⟩
  · intro a ha
    exact Finset.sum_eq_zero fun v hv => ite_eq_right
      (fun h => ha (Finset.mem_image.mpr ⟨v,hv,h⟩))
  rw [← hw.2.2]
  apply Finset.sum_image' w
  intro v _
  rw [Finset.sum_filter]
  rfl

theorem marginal_carried (hw : Carried w s) (j : J) :
    Carried (marginal s w j) (projected s j) := by
  refine ⟨marginal_face hw.1 j,?_⟩
  intro a ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.sum_pos' (fun u _ => ite_nonneg (hw.1.1 u) le_rfl)
    ⟨v,hv,by simpa using hw.2 v hv⟩

theorem marginal_continuous (s : Finset (∀ j, ι j)) (j : J) :
    Continuous (fun w => marginal s w j) := by
  apply continuous_pi
  intro a
  apply continuous_finsetSum
  intro v _
  by_cases h : v j = a
  · simp only [ite_eq_left h]
    exact continuous_apply v
  simp only [ite_eq_right h]
  exact continuous_const

theorem cut_sum (s : Finset (∀ j, ι j)) (w : (∀ j, ι j) → ℝ)
    (j : J) (a : ι j) (B : Finset (ι j)) (hB : projected s j ⊆ B) :
    (∑ b ∈ B, if b ≤ a then marginal s w j b else 0) =
      ∑ v ∈ s, if v j ≤ a then w v else 0 := by
  have he (b : ι j) : (if b ≤ a then marginal s w j b else 0) =
      ∑ v ∈ s, if v j = b then (if v j ≤ a then w v else 0) else 0 := by
    unfold marginal
    by_cases hb : b ≤ a
    · rw [ite_eq_left hb]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v j = b
      · simp [h,hb]
      simp [h]
    rw [ite_eq_right hb]
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : v j = b
    · simp [h,hb]
    simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  simp [Finset.sum_ite_eq,hB (Finset.mem_image_of_mem _ hv)]

end ANNS.ChapterIII.Triangulations.Prism
