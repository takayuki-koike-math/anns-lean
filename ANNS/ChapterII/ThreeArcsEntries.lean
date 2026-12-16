module

public import ANNS.ChapterII.ThreeArcsCocycle

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. The three integers determine the entire ordered cocycle. -/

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
open DegreeOne unitInterval
variable {G : Type} [AddCommGroup G]

def pick (i j : Fin 3) : ↥(V i ⊓ V j : Opens X) :=
  let := pair i j
  Classical.arbitrary _

def sample (u : Edges G) (i j : Fin 3) := entry u i j (pick i j).val

theorem sample_at (u : Edges G) {i j : Fin 3} {x : X} (hi : x ∈ V i) (hj : x ∈ V j) :
    entry u i j x = sample u i j := by
  have : PreconnectedSpace ↥((V i : Set X) ∩ V j) := by
    let := pair i j
    exact inferInstanceAs (PreconnectedSpace ↥(V i ⊓ V j : Opens X))
  exact (entry_local u i j).apply_eq_of_preconnectedSpace ⟨x,hi,hj⟩ (pick i j)

theorem sample_diagonal (u : Edges G) (hu : d (GX X G) V 1 u = 0) (i : Fin 3) :
    sample u i i = 0 := by
  have hi := (pick i i).property.1
  exact add_left_cancel ((entry_add u hu i i i _ hi hi hi).trans (add_zero _).symm)

theorem sample_opposite (u : Edges G) (hu : d (GX X G) V 1 u = 0) (i j : Fin 3) :
    sample u i j = -sample u j i := by
  have hi := (pick i j).property.1
  have hj := (pick i j).property.2
  have h := entry_add u hu i j i _ hi hj hi
  rw [sample_at u hi hj,sample_at u hj hi,sample_at u hi hi,sample_diagonal u hu] at h
  exact eq_neg_of_add_eq_zero_left h

theorem determined (u : Edges G) (hu : d (GX X G) V 1 u = 0) :
    u = triple (sample u 0 1) (sample u 1 2) (sample u 2 0) := by
  have he (i j : Fin 3) :
      sample u i j = weight (sample u 0 1) (sample u 1 2) (sample u 2 0) i j := by
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact sample_diagonal u hu _
    | exact sample_opposite u hu _ _
  funext t
  apply Subtype.ext
  funext x
  rw [← entry_eq,sample_at u (x.property 0) (x.property 1)]
  exact he _ _

theorem triple_injective (a b c a' b' c' : G) :
    triple a b c = triple a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  have hs (u v w : G) (i j) :
      sample (triple u v w) i j = weight u v w i j :=
    triple_entry _ _ _ (pick i j).property.1 (pick i j).property.2
  constructor
  · intro h
    have ht (i j) := (hs a b c i j).symm.trans
      ((congrArg (fun u ↦ sample u i j) h).trans (hs a' b' c' i j))
    exact ⟨ht 0 1,ht 1 2,ht 2 0⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

end ANNS.ChapterII.OrderedCech.ThreeArcs
