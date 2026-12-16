module

public import ANNS.ChapterII.ThreeArcsIntersection
public import ANNS.ChapterII.SingularEdgeOpen

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. Contractibility for arbitrary ordered intersections with repetitions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open ANNS.AlgebraicTopology Topology TopologicalComparison Comparison
attribute [local instance] has_ext

theorem repeat_index {x : X} {i j k : Fin 3} (hi : x ∈ V i) (hj : x ∈ V j) (hk : x ∈ V k) :
    i = j ∨ k = i ∨ k = j := by
  by_contra! e
  have h (l : Fin 3) : x ∈ V l := by
    rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl|rfl|rfl <;> assumption
  exact no_triple (h 0) (h 1) (h 2)

theorem good : Good V := by
  rintro n t ⟨x,hx⟩
  have hx' (i) : x ∈ V (t i) := Set.mem_iInter.mp hx i
  by_cases h : ∃ i, t 0 ≠ t i
  · obtain ⟨i,hi⟩ := h
    have he : (⋂ a, sets V (t a)) =
        ((V (t 0) ⊓ V (t i) : Opens X) : Set X) := by
      ext z
      exact ⟨fun hz ↦ ⟨Set.mem_iInter.mp hz 0,Set.mem_iInter.mp hz i⟩,fun hz ↦
        Set.mem_iInter.mpr fun a ↦ by
          rcases (repeat_index (hx' 0) (hx' i) (hx' a)).resolve_left hi with e|e
          · rw [e]; exact hz.1
          · rw [e]; exact hz.2⟩
    rw [he]
    exact pair _ _
  · have he : (⋂ a, sets V (t a)) = (V (t 0) : Set X) := by
      ext z
      exact ⟨fun hz ↦ Set.mem_iInter.mp hz 0,fun hz ↦ Set.mem_iInter.mpr fun a ↦ by
        rw [← (not_not.mp fun he ↦ h ⟨a,he⟩ : t 0 = t a)]
        exact hz⟩
    rw [he]
    exact patch _

def refinement : Refinement (coarse X) V := ⟨fun _ ↦ PUnit.unit,fun _ ↦ le_top⟩

def singular (G : Type) [AddCommGroup G] (m : ℕ) :
    Hc (GX X G) V m ≃+ SingularCohomology X G m :=
  (singularToCech total good G m).symm

end ANNS.ChapterII.OrderedCech.ThreeArcs
