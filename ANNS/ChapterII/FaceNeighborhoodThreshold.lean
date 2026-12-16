module

public import ANNS.ChapterII.ConvexGoodBarycentric
public import Mathlib.Topology.Homotopy.Basic

/-! # ANNS II.3.117. An intrinsic threshold for retracting onto an arbitrary union of closed faces. -/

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

/-- Union of the specified faces in the realization. We do not require fullness,
    local finiteness, compactness, or even that the family be nonempty. -/
def carrier (K : PreAbstractSimplicialComplex ι) (Δ : Set (Finset ι)) : Set (realization K) :=
  {x | ∃ s ∈ Δ, x.val ∈ closedFace s}

/-- At height a, the strictly higher coordinates all belong to a single allowed face. -/
def Fits (x : realization K) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ s : Finset ι, (s = ∅ ∨ s ∈ Δ) ∧ ∀ i ∉ s, x.val i ≤ a

theorem nonneg (x : realization K) (i : ι) : 0 ≤ x.val i := by
  obtain ⟨_,_,h⟩ := x.property
  exact h.1 i

def levels (s : Finset ι) (x : realization K) := insert (0:ℝ) (s.image x.val)

theorem attained (hx : x.val ∈ closedFace s) (t : Finset ι) :
    ∃ c ∈ levels s x, 0 ≤ c ∧ (∀ i ∉ t, x.val i ≤ c) ∧
      ∀ b, 0 ≤ b → (∀ i ∉ t, x.val i ≤ b) → c ≤ b := by
  let E := levels (s \ t) x
  have h₀ : (0:ℝ) ∈ E := Finset.mem_insert_self _ _
  have hn : E.Nonempty := ⟨0,h₀⟩
  have hc : 0 ≤ E.max' hn := Finset.le_max' E _ h₀
  refine ⟨E.max' hn,?_,hc,?_,?_⟩
  · rcases Finset.mem_insert.mp (E.max'_mem hn) with h|h
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.image_mono x.val Finset.sdiff_subset h))
  · intro i hi
    by_cases his : i ∈ s
    · exact Finset.le_max' E _ (Finset.mem_insert.mpr (.inr
        (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨his,hi⟩))))
    · rwa [hx.2.1 i his]
  · intro b hb h
    apply Finset.max'_le
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact h _ (Finset.mem_sdiff.mp hi).2

theorem exists_least (x : realization K) : ∃ a, IsLeast {t | Fits Δ x t} a := by
  obtain ⟨s,_,hs⟩ := x.property
  let F := (levels s x).filter (Fits Δ x)
  have hf : F.Nonempty := by
    obtain ⟨a,ha,h₀,he,_⟩ := attained hs ∅
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,h₀,∅,.inl rfl,he⟩⟩
  refine ⟨F.min' hf,(Finset.mem_filter.mp (F.min'_mem hf)).2,?_⟩
  rintro b ⟨hb,t,ht,he⟩
  obtain ⟨a,ha,h₀,h₁,h₂⟩ := attained hs t
  exact (F.min'_le a (Finset.mem_filter.mpr ⟨ha,h₀,t,ht,h₁⟩)).trans (h₂ b hb he)

def height (x : realization K) := (exists_least Δ x).choose

theorem fits (x : realization K) : Fits Δ x (height Δ x) :=
  (exists_least Δ x).choose_spec.1

theorem height_le (h : Fits Δ x a) : height Δ x ≤ a :=
  (exists_least Δ x).choose_spec.2 h

theorem height_nonneg (x : realization K) : 0 ≤ height Δ x := (fits Δ x).1

theorem height_zero (hx : x ∈ carrier K Δ) : height Δ x = 0 := by
  obtain ⟨s,hs,h⟩ := hx
  exact le_antisymm (height_le Δ ⟨le_rfl,s,.inr hs,fun i hi ↦ (h.2.1 i hi).le⟩)
    (height_nonneg _ _)

end ANNS.ChapterII.FaceNeighborhood
