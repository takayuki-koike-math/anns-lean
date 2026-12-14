module

public import ANNS.ChapterI.GreeneExhaustion

/-! # Consecutive compact layers for scalar approximation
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
variable (X : CompactExhaustion M)

def layer (j : ℕ) : Set ℕ :=
  {i | C.part i ⊆ C.old X (j+1) ∧ Disjoint (C.part i) (C.old X j)}

def fresh (j : ℕ) : Set M := ⋃ i ∈ C.layer X j,C.part i

theorem fresh_subset (j : ℕ) : C.fresh X j ⊆ C.old X (j+1) :=
  iUnion₂_subset fun _ hi ↦ hi.1

theorem fresh_disjoint (j : ℕ) : Disjoint (C.old X j) (C.fresh X j) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx'
  exact disjoint_left.mp hi.2 h hx

theorem mem_fresh {i : ℕ} {x : M} (hx : x ∈ C.part i) : ∃ j,x ∈ C.fresh X j := by
  classical
  have he : ∃ j,x ∈ C.old X j := by
    obtain ⟨j,hj⟩ := C.cofinal X (C.compact i)
    exact ⟨j,hj hx⟩
  have hm := Nat.find_spec he
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro hz
    rw [hz] at hm
    exact hm)
  rw [hj] at hm
  have hn := Nat.find_min he (show j < Nat.find he by omega)
  have hs := (C.old_saturated X (j+1) i).resolve_left (fun h ↦ disjoint_left.mp h hx hm)
  have hd := (C.old_saturated X j i).resolve_right (fun h ↦ hn (h hx))
  exact ⟨j,mem_iUnion₂.mpr ⟨i,⟨hs,hd⟩,hx⟩⟩

variable [T2Space M] [LocallyConnectedSpace M] [PreconnectedSpace M] [NoncompactSpace M]

theorem layer_finite (j : ℕ) : (C.layer X j).Finite := by
  refine (C.finite _ (C.old_compact X (j+1))).subset ?_
  intro i hi
  obtain ⟨x,hx⟩ := (C.connected i).nonempty
  exact ⟨x,hx,hi.1 hx⟩

theorem fresh_compact (j : ℕ) : IsCompact (C.fresh X j) :=
  (C.layer_finite X j).isCompact_biUnion fun i _ ↦ C.compact i

theorem fresh_noHoles (j : ℕ) : NoHoles (C.old X j ∪ C.fresh X j) :=
  C.attach_many (C.old_compact X j) (C.old_noHoles X j) (C.layer_finite X j) (fun _ hi ↦ hi.2)

end Colour

end ANNS.GreeneWu
