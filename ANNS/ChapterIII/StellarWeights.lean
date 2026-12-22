module

public import ANNS.ChapterIII.SeparatedFaces

/-! # Coordinates on the small simplices after simultaneous subdivision -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Simultaneous

open CWBridge

variable {Y : Type} {S : Set X} {T : Triangulation X ι}


def slot (y : Y) : Option ι ↪ ι ⊕ Y where
  toFun
    | none => .inr y
    | some i => .inl i
  inj' := by rintro (_|a) (_|b) e <;> simp_all

def shift (y : Y) (z : Option ι → ℝ) : ι ⊕ Y → ℝ
  | .inl i => z (some i)
  | .inr w => if w = y then z none else 0

theorem shift_slot (y : Y) (z : Option ι → ℝ) (i : Option ι) :
    shift y z (slot y i) = z i := by cases i <;> simp [slot,shift]

theorem continuous_shift (y : Y) : Continuous (shift (ι := ι) y) := by
  apply continuous_pi
  rintro (i|w)
  · exact continuous_apply _
  change Continuous (fun z : Option ι → ℝ => if w = y then z none else 0)
  by_cases h : w = y
  · simp only [h,ite_true]
    exact continuous_apply _
  · simp only [ite_eq_right h]
    exact continuous_const

def slotEquiv (y : Y) (u : Finset (Option ι)) : u ≃ u.map (slot y) :=
  Equiv.ofBijective (fun i => ⟨slot y i.val,Finset.mem_map.mpr ⟨_,i.property,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext ((slot y).injective (congrArg Subtype.val h))
    · intro i
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp i.property
      exact ⟨⟨_,hj⟩,Subtype.ext he⟩)

theorem shifted (y : Y) (u : Finset (Option ι)) (x : closedFace u) :
    shift y x.val = (FaceDisk.relabel (slotEquiv y u) x).val := by
  funext v
  by_cases hm : v ∈ u.map (slot y)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
    rw [shift_slot]
    change x.val j = FaceDisk.transfer (slotEquiv y u) x.val (slotEquiv y u ⟨j,hj⟩).val
    simp [FaceDisk.transfer]
  rw [(FaceDisk.relabel (slotEquiv y u) x).property.2.1 _ hm]
  cases v with
  | inl i =>
    exact x.property.2.1 _ fun hi => hm (Finset.mem_map.mpr ⟨some i,hi,rfl⟩)
  | inr w =>
    by_cases h : w = y
    · subst w
      simp only [shift,ite_true]
      exact x.property.2.1 _ fun hi => hm (Finset.mem_map.mpr ⟨none,hi,rfl⟩)
    simp only [shift,ite_eq_right h]

theorem shift_range (y : Y) (u : Finset (Option ι)) :
    range (fun x : closedFace u => shift y x.val) = closedFace (u.map (slot y)) := by
  let e := FaceDisk.relabel (slotEquiv y u)
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change shift y x.val ∈ _
    rw [shifted y u x]
    exact (e x).property
  intro hz
  refine ⟨e.symm ⟨z,hz⟩,?_⟩
  change shift y (e.symm ⟨z,hz⟩).val = z
  rw [shifted y u (e.symm ⟨z,hz⟩)]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)

theorem shift_injective (y : Y) : Injective (shift (ι := ι) y) := by
  intro z w e
  funext i
  rw [← shift_slot y z i,← shift_slot y w i,e]

end Simultaneous
end ANNS.ChapterIII.Triangulations
