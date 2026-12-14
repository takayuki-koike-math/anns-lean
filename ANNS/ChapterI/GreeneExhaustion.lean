module

public import ANNS.ChapterI.GreeneFilling
public import ANNS.ChapterI.GreeneColour

/-! # Greene–Wu Lemma 9 — cofinal compact sets which do not cut any member of a colour
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {M : Type*} [TopologicalSpace M] {K L : Set M}
namespace Colour

variable (C : Colour M)

def pad (K : Set M) : Set M := K ∪ ⋃ i ∈ {i | (C.part i ∩ K).Nonempty},C.part i

theorem pad_compact (hk : IsCompact K) : IsCompact (C.pad K) :=
  hk.union ((C.finite K hk).isCompact_biUnion fun i _ ↦ C.compact i)

theorem pad_mono (h : K ⊆ L) : C.pad K ⊆ C.pad L := by
  refine union_subset_union h ?_
  intro x hx
  obtain ⟨i,⟨y,hy,hy'⟩,hi⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,⟨y,hy,h hy'⟩,hi⟩

theorem pad_saturated (K : Set M) (i : ℕ) :
    Disjoint (C.part i) (C.pad K) ∨ C.part i ⊆ C.pad K := by
  by_cases hi : (C.part i ∩ K).Nonempty
  · exact Or.inr (fun _ hx ↦ Or.inr (mem_iUnion₂.mpr ⟨i,hi,hx⟩))
  left
  rw [disjoint_left]
  rintro x hx (hx'|hx')
  · exact hi ⟨x,hx,hx'⟩
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx'
  exact disjoint_left.mp (C.separate i j (by rintro rfl; exact hi hj)) hx hxj

variable (X : CompactExhaustion M)

def old : ℕ → Set M
  | 0 => ∅
  | i+1 => fill (C.pad (X i))

theorem old_saturated (n i : ℕ) :
    Disjoint (C.part i) (C.old X n) ∨ C.part i ⊆ C.old X n := by
  cases n with
  | zero => exact Or.inl (by simp [old])
  | succ j => exact fill_saturated (C.connected i).2 (C.pad_saturated (X j) i)

theorem old_mono : Monotone (C.old X) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact empty_subset _
  | succ i => exact fill_mono (C.pad_mono (X.subset (Nat.le_succ i)))

theorem cofinal (hk : IsCompact K) : ∃ i,K ⊆ C.old X i := by
  obtain ⟨i,hi⟩ := X.exists_superset_of_isCompact hk
  exact ⟨i+1,fun _ hx ↦ Or.inl (Or.inl (hi hx))⟩

variable [T2Space M] [LocallyConnectedSpace M] [PreconnectedSpace M] [NoncompactSpace M]

theorem old_compact (i : ℕ) : IsCompact (C.old X i) := by
  cases i with
  | zero => exact isCompact_empty
  | succ i => exact fill_compact X (C.pad_compact (X.isCompact i))

omit [T2Space M] [LocallyConnectedSpace M] in
theorem old_noHoles (i : ℕ) : NoHoles (C.old X i) := by
  cases i with
  | zero => exact noHoles_empty
  | succ i => exact fill_noHoles _

end Colour

end ANNS.GreeneWu
