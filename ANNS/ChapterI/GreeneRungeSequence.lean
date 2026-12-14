module

public import ANNS.ChapterI.GreeneRungeClosed

/-! # Compact approximation along an exhaustion with no holes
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
open EllipticLocal CoordinatePDE

variable {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {K L U : Set M} {p : M}

variable [LocallyCompactSpace M] [SigmaCompactSpace M] [PreconnectedSpace M] [NoncompactSpace M]

theorem NoHoles.exhaust (hh : NoHoles K) (hk : IsCompact K) :
    ∃ D : ℕ → Set M,D 0 = K ∧ Monotone D ∧ (∀ i,IsCompact (D i)) ∧
      (∀ i,NoHoles (D i)) ∧ ∀ p : M,∃ i,D i ∈ 𝓝 p := by
  let X := CompactExhaustion.choice M
  let D : ℕ → Set M := fun i ↦ Nat.casesOn i K (fun j ↦ fill (K ∪ X j))
  refine ⟨D,rfl,monotone_nat_of_le_succ ?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact subset_union_left.trans (subset_fill _)
    · exact fill_mono (union_subset_union_right _ ((X.subset_interior_succ i).trans interior_subset))
  · rintro (_|i)
    · exact hk
    · exact fill_compact X (hk.union (X.isCompact i))
  · rintro (_|i)
    · exact hh
    · exact fill_noHoles _
  · intro p
    obtain ⟨i,hi⟩ := X.exists_superset_of_isCompact (isCompact_singleton (x := p))
    refine ⟨i+1+1,mem_of_superset (mem_interior_iff_mem_nhds.mp
      (X.subset_interior_succ i (hi (mem_singleton p)))) ?_⟩
    exact subset_union_right.trans (subset_fill _)

omit [PreconnectedSpace M] [NoncompactSpace M] [SigmaCompactSpace M] [T2Space M]
  [LocallyCompactSpace M] [LocallyPathConnectedSpace M] in
theorem dependent_sequence {P : ℕ → C(M,ℝ) → Prop}
    {Q : ℕ → C(M,ℝ) → C(M,ℝ) → Prop} {f : C(M,ℝ)} (h : P 0 f)
    (hs : ∀ i,∀ g,P i g → ∃ u,P (i+1) u ∧ Q i g u) :
    ∃ F : ℕ → C(M,ℝ),F 0 = f ∧ (∀ i,P i (F i)) ∧ ∀ i,Q i (F i) (F (i+1)) := by
  let E (i) := {g // P i g}
  let G (i : ℕ) (g : E i) : E (i+1) := ⟨(hs i g.val g.property).choose,
    (hs i g.val g.property).choose_spec.1⟩
  let A : ∀ i,E i := Nat.rec (motive := E) ⟨f,h⟩ G
  exact ⟨fun i ↦ (A i).val,rfl,fun i ↦ (A i).property,
    fun i ↦ (hs i _ (A i).property).choose_spec.2⟩

end ANNS.GreeneWu
