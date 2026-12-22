module

public import ANNSUedaBridge.SumCoordinates

/-! # ANNS IV.1.28. Increasing closed spaces covering the direct sum. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open DirectSum
namespace Sequence
variable (A : Sequence)

open scoped Sequence

/-- Elements with only the first n components possibly nonzero. -/
def partialSpace (n : ℕ) : Submodule ℂ A.SumSpace where
  carrier := {x | ∀ i, n ≤ i → A.coord i x = 0}
  zero_mem' i _ := map_zero _
  add_mem' {x y} hx hy i h := by rw [map_add,hx i h,hy i h,add_zero]
  smul_mem' c x hx i h := by rw [map_smul,hx i h,smul_zero]

theorem partial_mono : Monotone A.partialSpace :=
  fun _ _ h _ hx i hi => hx i (h.trans hi)

theorem partial_closed [∀ i,T2Space (A.E i)] (n : ℕ) :
    IsClosed (A.partialSpace n : Set A.SumSpace) := by
  change IsClosed {x | ∀ i, n ≤ i → A.coord i x = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (A.continuous_coord i) continuous_const

theorem single_mem (i : ℕ) (x : A.E i) : A.single i x ∈ A.partialSpace (i+1) := by
  intro j hj
  simp [A.coord_single,Nat.ne_of_lt hj]

theorem sum_induction {P : A.SumSpace → Prop} (x : A.SumSpace) (hz : P 0)
    (hs : ∀ i b,P (A.single i b)) (ha : ∀ x y,P x → P y → P (x+y)) : P x :=
  DirectSum.induction_on (β:=A.E) (motive:=P) x hz hs ha

theorem partial_cover (x : A.SumSpace) : ∃ n,x ∈ A.partialSpace n := by
  apply A.sum_induction x
  · exact ⟨0,Submodule.zero_mem _⟩
  · exact fun i b => ⟨_,A.single_mem i b⟩
  rintro x y ⟨n,h⟩ ⟨m,k⟩
  exact ⟨max n m,Submodule.add_mem _ (A.partial_mono (le_max_left _ _) h)
    (A.partial_mono (le_max_right _ _) k)⟩

end Sequence

end
end ANNS.ChapterIV.JetTopology
