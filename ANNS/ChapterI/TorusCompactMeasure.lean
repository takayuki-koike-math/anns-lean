module

public import ANNS.ChapterI.TorusLocalLp

/-! # Compact-set domination by torus Haar measure

The pushforward of Euclidean volume restricted to a compact set is bounded
by a finite multiple of the actual torus Haar measure. This bound is uniform
in the function and is the key to transporting L2 convergence locally.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ENNReal

namespace ANNS.TorusL2

theorem compact_map_le {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    ∃ C : ℕ,(volume.restrict K).map (quotientMap n) ≤ C • haar n := by
  apply hK.induction_on (p := fun S ↦ ∃ C : ℕ,(volume.restrict S).map (quotientMap n) ≤ C • haar n)
  · exact ⟨0,by simp⟩
  · intro S T hST
    rintro ⟨C,hC⟩
    exact ⟨C,(Measure.map_mono (Measure.restrict_mono_set volume hST)
      (quotientMap_continuous n).measurable).trans hC⟩
  · intro S T
    rintro ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D,?_⟩
    have h := Measure.map_mono (Measure.restrict_union_le (μ := volume) S T)
      (quotientMap_continuous n).measurable
    rw [Measure.map_add _ _ (quotientMap_continuous n).measurable] at h
    exact h.trans (by simpa only [add_nsmul] using add_le_add hC hD)
  · intro x _
    refine ⟨cell (fun i ↦ x i-1/2),nhdsWithin_le_nhds (cell_nhds x),1,?_⟩
    rw [(quotient_cell_measurePreserving _).map_eq,one_smul]

end ANNS.TorusL2
