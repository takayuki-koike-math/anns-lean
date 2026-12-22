module

public import ANNS.ChapterIII.SerreTranspose

/-! # ANNS III.2.132. The supported annihilator criterion, including the zero denominator -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology Function Set

variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, TopologicalSpace (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)
    (j : ℕ)

/-- The statement in (vi) before replacing continuous duals by local currents.
The vector being tested is not assumed closed. -/
def ExactPrimal : Prop :=
  ∀ x : F j, (∀ T : closedDual D h j, T.val x = 0) ↔
    ∃ z : cycles (delta D) j, z ∈ boundaries (delta D) (square D h) j ∧ z.val = x

variable [∀ n, PolynormableSpace ℂ (F n)] [∀ n, T2Space (F n)]

theorem annihilated_closed {x : F j} (hx : ∀ T : closedDual D h j, T.val x = 0) :
    D j x = 0 := by
  by_contra hn
  obtain ⟨T,hT⟩ := DualPair.exists_dual_eq_one hn
  exact one_ne_zero (hT.symm.trans (hx (transposeToCycles D h j T)))

variable [∀ n, IsTopologicalAddGroup (F n)]

theorem primal_iff :
    ExactPrimal D h j ↔ T2Space (Group D h j) := by
  rw [t2_iff]
  constructor
  · intro he
    have eqn : (boundaries (delta D) (square D h) j : Set (cycles (delta D) j)) =
        ⋂ T : closedDual D h j, {x | T.val x.val = 0} := by
      ext x
      rw [mem_iInter]
      exact ⟨fun hx T ↦ T.property x hx, fun hx ↦ by
        obtain ⟨z,hz,hzx⟩ := (he x.val).mp hx
        exact (show z = x from Subtype.ext hzx) ▸ hz⟩
    rw [eqn]
    exact isClosed_iInter fun T ↦ isClosed_eq (T.val.continuous.comp continuous_subtypeVal)
      continuous_const
  · intro hc x
    constructor
    · intro hx
      let z : cycles (delta D) j := ⟨x,annihilated_closed D h j hx⟩
      refine ⟨z,?_,rfl⟩
      by_contra hn
      obtain ⟨L,hL,hl⟩ := DualPair.separating_submodule _ hc hn
      obtain ⟨T,hT⟩ := StrongDual.exists_extension (cycles (delta D) j) L
      have ht : T ∈ closedDual D h j := fun u hu ↦ (hT u).trans (hL u hu)
      exact one_ne_zero (hl.symm.trans ((hT z).symm.trans (hx ⟨T,ht⟩)))
    · rintro ⟨z,hz,rfl⟩ T
      exact T.property z hz

end ANNS.ChapterIII.DolbeaultQuotient
